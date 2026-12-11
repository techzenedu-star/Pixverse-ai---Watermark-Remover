/* inpaint.js — In-browser watermark removal engine (works in Window & Web Worker) */
(() => {
  'use strict';

  function buildMask(W, H, boxes, pad = 0) {
    const mask = new Uint8Array(W * H);
    if (!boxes || !boxes.length) return mask;
    for (const b of boxes) {
      const x0 = Math.max(0, Math.floor(b.x - pad));
      const y0 = Math.max(0, Math.floor(b.y - pad));
      const x1 = Math.min(W, Math.ceil(b.x + b.w + pad));
      const y1 = Math.min(H, Math.ceil(b.y + b.h + pad));
      for (let y = y0; y < y1; y++) {
        const row = y * W;
        for (let x = x0; x < x1; x++) mask[row + x] = 1;
      }
    }
    return mask;
  }

  function planRegions(mask, W, H, marginFn) {
    const visited = new Uint8Array(W * H);
    const queue = new Int32Array(W * H);
    const rawRects = [];

    for (let i = 0; i < W * H; i++) {
      if (!mask[i] || visited[i]) continue;
      let head = 0, tail = 0;
      queue[tail++] = i;
      visited[i] = 1;
      let minX = W, minY = H, maxX = 0, maxY = 0;

      while (head < tail) {
        const cur = queue[head++];
        const x = cur % W;
        const y = (cur - x) / W;
        if (x < minX) minX = x;
        if (x > maxX) maxX = x;
        if (y < minY) minY = y;
        if (y > maxY) maxY = y;

        if (x > 0 && mask[cur - 1] && !visited[cur - 1]) { visited[cur - 1] = 1; queue[tail++] = cur - 1; }
        if (x + 1 < W && mask[cur + 1] && !visited[cur + 1]) { visited[cur + 1] = 1; queue[tail++] = cur + 1; }
        if (y > 0 && mask[cur - W] && !visited[cur - W]) { visited[cur - W] = 1; queue[tail++] = cur - W; }
        if (y + 1 < H && mask[cur + W] && !visited[cur + W]) { visited[cur + W] = 1; queue[tail++] = cur + W; }
      }

      const bw = maxX - minX + 1;
      const bh = maxY - minY + 1;
      const mRaw = typeof marginFn === 'function' ? marginFn(bw, bh) : (Number.isFinite(marginFn) ? marginFn : 16);
      const m = Math.max(2, Math.round(mRaw));

      rawRects.push({
        x0: Math.max(0, minX - m),
        y0: Math.max(0, minY - m),
        x1: Math.min(W, maxX + 1 + m),
        y1: Math.min(H, maxY + 1 + m),
      });
    }

    // Merge overlapping padded regions
    let merged = true;
    while (merged) {
      merged = false;
      for (let i = 0; i < rawRects.length; i++) {
        for (let j = i + 1; j < rawRects.length; j++) {
          const a = rawRects[i], b = rawRects[j];
          if (a.x0 <= b.x1 && a.x1 >= b.x0 && a.y0 <= b.y1 && a.y1 >= b.y0) {
            a.x0 = Math.min(a.x0, b.x0);
            a.y0 = Math.min(a.y0, b.y0);
            a.x1 = Math.max(a.x1, b.x1);
            a.y1 = Math.max(a.y1, b.y1);
            rawRects.splice(j, 1);
            merged = true;
            break;
          }
        }
        if (merged) break;
      }
    }

    return rawRects.map((r) => {
      const w = r.x1 - r.x0;
      const h = r.y1 - r.y0;
      const subMask = new Uint8Array(w * h);
      for (let y = 0; y < h; y++) {
        const srcRow = (r.y0 + y) * W + r.x0;
        const dstRow = y * w;
        for (let x = 0; x < w; x++) subMask[dstRow + x] = mask[srcRow + x];
      }
      return { x: r.x0, y: r.y0, w, h, mask: subMask };
    });
  }

  function getMaskedIndices(mask) {
    let count = 0;
    for (let i = 0; i < mask.length; i++) if (mask[i]) count++;
    const list = new Int32Array(count);
    let k = 0;
    for (let i = 0; i < mask.length; i++) if (mask[i]) list[k++] = i;
    return list;
  }

  function directionalInit(r, g, b, mask, w, h) {
    const n = w * h;
    const leftX = new Int32Array(n);
    const rightX = new Int32Array(n);
    const topY = new Int32Array(n);
    const botY = new Int32Array(n);

    let knownSumR = 0, knownSumG = 0, knownSumB = 0, knownCount = 0;

    for (let y = 0; y < h; y++) {
      const row = y * w;
      let last = -1;
      for (let x = 0; x < w; x++) {
        const idx = row + x;
        if (!mask[idx]) {
          last = x;
          knownSumR += r[idx]; knownSumG += g[idx]; knownSumB += b[idx]; knownCount++;
        } else {
          leftX[idx] = last;
        }
      }
      last = -1;
      for (let x = w - 1; x >= 0; x--) {
        const idx = row + x;
        if (!mask[idx]) last = x;
        else rightX[idx] = last;
      }
    }

    if (knownCount === 0) return false;
    const fallbackR = knownSumR / knownCount;
    const fallbackG = knownSumG / knownCount;
    const fallbackB = knownSumB / knownCount;

    for (let x = 0; x < w; x++) {
      let last = -1;
      for (let y = 0; y < h; y++) {
        const idx = y * w + x;
        if (!mask[idx]) last = y;
        else topY[idx] = last;
      }
      last = -1;
      for (let y = h - 1; y >= 0; y--) {
        const idx = y * w + x;
        if (!mask[idx]) last = y;
        else botY[idx] = last;
      }
    }

    for (let y = 0; y < h; y++) {
      const row = y * w;
      for (let x = 0; x < w; x++) {
        const idx = row + x;
        if (!mask[idx]) continue;

        let sr = 0, sg = 0, sb = 0, sw = 0;

        const lx = leftX[idx];
        if (lx !== -1) {
          const d = x - lx; const wt = 1 / (d * d); const k = row + lx;
          sr += r[k] * wt; sg += g[k] * wt; sb += b[k] * wt; sw += wt;
        }
        const rx = rightX[idx];
        if (rx !== -1) {
          const d = rx - x; const wt = 1 / (d * d); const k = row + rx;
          sr += r[k] * wt; sg += g[k] * wt; sb += b[k] * wt; sw += wt;
        }
        const ty = topY[idx];
        if (ty !== -1) {
          const d = y - ty; const wt = 1 / (d * d); const k = ty * w + x;
          sr += r[k] * wt; sg += g[k] * wt; sb += b[k] * wt; sw += wt;
        }
        const by = botY[idx];
        if (by !== -1) {
          const d = by - y; const wt = 1 / (d * d); const k = by * w + x;
          sr += r[k] * wt; sg += g[k] * wt; sb += b[k] * wt; sw += wt;
        }

        if (sw > 0) {
          r[idx] = sr / sw; g[idx] = sg / sw; b[idx] = sb / sw;
        } else {
          r[idx] = fallbackR; g[idx] = fallbackG; b[idx] = fallbackB;
        }
      }
    }
    return true;
  }

  function sorSmooth(r, g, b, maskedList, w, h, iterations, omega) {
    const len = maskedList.length;
    if (!len) return;

    for (let it = 0; it < iterations; it++) {
      for (let i = 0; i < len; i++) {
        const idx = maskedList[i];
        const x = idx % w;
        const y = (idx - x) / w;
        let sr = 0, sg = 0, sb = 0, cnt = 0;

        if (x > 0) { const k = idx - 1; sr += r[k]; sg += g[k]; sb += b[k]; cnt++; }
        if (x + 1 < w) { const k = idx + 1; sr += r[k]; sg += g[k]; sb += b[k]; cnt++; }
        if (y > 0) { const k = idx - w; sr += r[k]; sg += g[k]; sb += b[k]; cnt++; }
        if (y + 1 < h) { const k = idx + w; sr += r[k]; sg += g[k]; sb += b[k]; cnt++; }

        if (cnt > 0) {
          const inv = 1 / cnt;
          r[idx] += omega * (sr * inv - r[idx]);
          g[idx] += omega * (sg * inv - g[idx]);
          b[idx] += omega * (sb * inv - b[idx]);
        }
      }
    }
  }

  function fastFillRGBA(data, w, h, mask) {
    const n = w * h;
    const r = new Float32Array(n);
    const g = new Float32Array(n);
    const b = new Float32Array(n);

    for (let i = 0, p = 0; i < n; i++, p += 4) {
      r[i] = data[p]; g[i] = data[p + 1]; b[i] = data[p + 2];
    }

    if (!directionalInit(r, g, b, mask, w, h)) return;
    const maskedList = getMaskedIndices(mask);
    sorSmooth(r, g, b, maskedList, w, h, 10, 1.45);
    sorSmooth(r, g, b, maskedList, w, h, 3, 1.0);

    for (let i = 0; i < maskedList.length; i++) {
      const idx = maskedList[i];
      const p = idx * 4;
      data[p] = Math.max(0, Math.min(255, Math.round(r[idx])));
      data[p + 1] = Math.max(0, Math.min(255, Math.round(g[idx])));
      data[p + 2] = Math.max(0, Math.min(255, Math.round(b[idx])));
    }
  }

  function solveRegionMultiscale(r0, g0, b0, mask0, w0, h0, onStep) {
    const levels = [{ w: w0, h: h0, r: r0, g: g0, b: b0, mask: mask0 }];

    // Build coarse-to-fine pyramid so gradients cross large watermarks seamlessly
    while (levels.length < 8) {
      const cur = levels[levels.length - 1];
      if (cur.w <= 8 || cur.h <= 8) break;
      const nw = Math.ceil(cur.w / 2);
      const nh = Math.ceil(cur.h / 2);
      const nr = new Float32Array(nw * nh);
      const ng = new Float32Array(nw * nh);
      const nb = new Float32Array(nw * nh);
      const nmask = new Uint8Array(nw * nh);
      let anyMasked = false;

      for (let y = 0; y < nh; y++) {
        const sy0 = y * 2;
        const sy1 = Math.min(cur.h - 1, sy0 + 1);
        for (let x = 0; x < nw; x++) {
          const sx0 = x * 2;
          const sx1 = Math.min(cur.w - 1, sx0 + 1);
          const coords = [
            sy0 * cur.w + sx0,
            sy0 * cur.w + sx1,
            sy1 * cur.w + sx0,
            sy1 * cur.w + sx1,
          ];
          let sr = 0, sg = 0, sb = 0, known = 0;
          for (let c = 0; c < 4; c++) {
            const k = coords[c];
            if (!cur.mask[k]) {
              sr += cur.r[k]; sg += cur.g[k]; sb += cur.b[k]; known++;
            }
          }
          const di = y * nw + x;
          if (known > 0) {
            nr[di] = sr / known; ng[di] = sg / known; nb[di] = sb / known;
            nmask[di] = 0;
          } else {
            nmask[di] = 1;
            anyMasked = true;
          }
        }
      }

      levels.push({ w: nw, h: nh, r: nr, g: ng, b: nb, mask: nmask });
      if (!anyMasked) break;
    }

    const totalLevels = levels.length;

    // Solve from coarsest level back up to full resolution
    for (let li = totalLevels - 1; li >= 0; li--) {
      const L = levels[li];
      const maskedList = getMaskedIndices(L.mask);

      if (li === totalLevels - 1) {
        if (maskedList.length) {
          if (!directionalInit(L.r, L.g, L.b, L.mask, L.w, L.h)) return;
          sorSmooth(L.r, L.g, L.b, maskedList, L.w, L.h, 60, 1.6);
        }
      } else {
        const P = levels[li + 1];
        // Bilinear upsample from coarser level into masked pixels
        for (let i = 0; i < maskedList.length; i++) {
          const idx = maskedList[i];
          const x = idx % L.w;
          const y = (idx - x) / L.w;
          const px = Math.min(P.w - 1, Math.max(0, (x + 0.5) * 0.5 - 0.5));
          const py = Math.min(P.h - 1, Math.max(0, (y + 0.5) * 0.5 - 0.5));
          const x0 = Math.floor(px), y0 = Math.floor(py);
          const x1 = Math.min(P.w - 1, x0 + 1), y1 = Math.min(P.h - 1, y0 + 1);
          const fx = px - x0, fy = py - y0;

          const i00 = y0 * P.w + x0;
          const i10 = y0 * P.w + x1;
          const i01 = y1 * P.w + x0;
          const i11 = y1 * P.w + x1;

          const w00 = (1 - fx) * (1 - fy);
          const w10 = fx * (1 - fy);
          const w01 = (1 - fx) * fy;
          const w11 = fx * fy;

          L.r[idx] = P.r[i00] * w00 + P.r[i10] * w10 + P.r[i01] * w01 + P.r[i11] * w11;
          L.g[idx] = P.g[i00] * w00 + P.g[i10] * w10 + P.g[i01] * w01 + P.g[i11] * w11;
          L.b[idx] = P.b[i00] * w00 + P.b[i10] * w10 + P.b[i01] * w01 + P.b[i11] * w11;
        }

        const iters = li === 0 ? 85 : 45;
        const omega = li === 0 ? 1.72 : 1.65;
        sorSmooth(L.r, L.g, L.b, maskedList, L.w, L.h, iters, omega);
        if (li === 0) sorSmooth(L.r, L.g, L.b, maskedList, L.w, L.h, 6, 1.0);
      }

      if (onStep) onStep((totalLevels - li) / totalLevels);
    }
  }

  function inpaintRGBA(data, W, H, mask, onProgress) {
    const regions = planRegions(mask, W, H, (bw, bh) =>
      Math.max(20, Math.min(64, Math.round(Math.max(bw, bh) * 0.4)))
    );

    if (!regions.length) {
      if (onProgress) onProgress(1);
      return;
    }

    for (let ri = 0; ri < regions.length; ri++) {
      const R = regions[ri];
      const n = R.w * R.h;
      const r = new Float32Array(n);
      const g = new Float32Array(n);
      const b = new Float32Array(n);

      for (let y = 0; y < R.h; y++) {
        const srcRow = (R.y + y) * W + R.x;
        const dstRow = y * R.w;
        for (let x = 0; x < R.w; x++) {
          const p = (srcRow + x) * 4;
          const di = dstRow + x;
          r[di] = data[p];
          g[di] = data[p + 1];
          b[di] = data[p + 2];
        }
      }

      solveRegionMultiscale(r, g, b, R.mask, R.w, R.h, (frac) => {
        if (onProgress) onProgress((ri + frac) / regions.length);
      });

      for (let y = 0; y < R.h; y++) {
        const srcRow = (R.y + y) * W + R.x;
        const dstRow = y * R.w;
        for (let x = 0; x < R.w; x++) {
          const di = dstRow + x;
          if (!R.mask[di]) continue;
          const p = (srcRow + x) * 4;
          data[p] = Math.max(0, Math.min(255, Math.round(r[di])));
          data[p + 1] = Math.max(0, Math.min(255, Math.round(g[di])));
          data[p + 2] = Math.max(0, Math.min(255, Math.round(b[di])));
        }
      }
    }

    if (onProgress) onProgress(1);
  }

  globalThis.Inpaint = {
    buildMask,
    planRegions,
    fastFillRGBA,
    inpaintRGBA,
  };
})();