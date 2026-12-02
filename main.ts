// Nonogram solver v2 (clean) — verified line-DP + damped cavity BP + BP-guided DFS.
// Grid: 0=U, 1=F, 2=E. Work counted in line-length units. Deterministic.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
const U = 0, F = 1, E = 2;
function ps(t) {
  const ls = t.trim().split('\n');
  const [W, H] = ls[0].split(' ').map(Number);
  const cl = (s) => (s === '0' ? [] : s.split(' ').map(Number));
  const rows = [], cols = [];
  for (let y = 0; y < H; y++) rows.push(cl(ls[1 + y]));
  for (let x = 0; x < W; x++) cols.push(cl(ls[1 + H + x]));
  return { W, H, rows, cols };
}
// lineDP: clue, w0/w1 weights; mode 0 = exact forced values -> st.out; mode 1 = BP msgs.
// Returns Z (0 => infeasible).
function lineDP(clue, w0, w1, L, mode, st) {
  const k = clue.length, S = L + 1;
  const fwd = st.fwd, bwd = st.bwd;
  fwd[0] = 1;
  for (let i = 1; i <= L; i++) fwd[i] = fwd[i - 1] * w0[i - 1];
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1], base = j * S, prev = (j - 1) * S;
    fwd[base] = 0;
    for (let i = 1; i <= L; i++) {
      let v = fwd[base + i - 1] * w0[i - 1];
      const s = i - len;
      if (s >= 0) {
        let p = 1;
        for (let t = s; t < i; t++) { p *= w1[t]; if (p === 0) break; }
        if (p !== 0) {
          if (s === 0) { if (j === 1) v += p; }
          else v += fwd[prev + s - 1] * w0[s - 1] * p;
        }
      }
      fwd[base + i] = v;
    }
  }
  const bK = (k + 1) * S;
  bwd[bK + L] = 1;
  for (let i = L - 1; i >= 0; i--) bwd[bK + i] = w0[i] * bwd[bK + i + 1];
  for (let j = k; j >= 1; j--) {
    const len = clue[j - 1], base = j * S, next = (j + 1) * S;
    bwd[base + L] = 0;
    for (let i = L - 1; i >= 0; i--) {
      let v = w0[i] * bwd[base + i + 1];
      const e = i + len;
      if (e <= L) {
        let p = 1;
        for (let t = i; t < e; t++) { p *= w1[t]; if (p === 0) break; }
        if (p !== 0) {
          if (e === L) { if (j === k) v += p; }
          else v += p * w0[e] * bwd[next + e + 1];
        }
      }
      bwd[base + i] = v;
    }
  }
  const Z = fwd[k * S + L];
  if (Z === 0) return 0;
  if (mode === 0) {
    const out = st.out, fl = st.fl;
    for (let i = 0; i <= L; i++) fl[i] = 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      for (let s = 0; s + len <= L; s++) {
        const e = s + len;
        let p = 1;
        for (let t = s; t < e; t++) { p *= w1[t]; if (p === 0) break; }
        if (p === 0) continue;
        let pre;
        if (s === 0) pre = j === 1 ? 1 : 0;
        else pre = (fwd[(j - 1) * S + s - 1] > 0 && w0[s - 1] > 0) ? 1 : 0;
        if (!pre) continue;
        let suf;
        if (e === L) suf = j === k ? 1 : 0;
        else suf = (w0[e] > 0 && bwd[(j + 1) * S + e + 1] > 0) ? 1 : 0;
        if (!suf) continue;
        fl[s]++; fl[e]--;
      }
    }
    let run = 0;
    for (let c = 0; c < L; c++) {
      run += fl[c];
      const canF = run > 0;
      let canE = false;
      for (let j = 0; j <= k; j++) {
        if (fwd[j * S + c] > 0 && bwd[(j + 1) * S + c + 1] > 0) { canE = true; break; }
      }
      out[c] = !canF && !canE ? -1 : !canF ? E : !canE ? F : U;
    }
    return Z;
  }
  const msg0 = st.msg0, msg1 = st.msg1;
  for (let c = 0; c < L; c++) { msg0[c] = 0; msg1[c] = 0; }
  for (let c = 0; c < L; c++) {
    let s = 0;
    for (let j = 0; j <= k; j++) s += fwd[j * S + c] * bwd[(j + 1) * S + c + 1];
    msg0[c] = s;
  }
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let s = 0; s + len <= L; s++) {
      const e = s + len;
      let pre;
      if (s === 0) pre = j === 1 ? 1 : 0;
      else pre = fwd[(j - 1) * S + s - 1] * w0[s - 1];
      if (pre === 0) continue;
      let suf;
      if (e === L) suf = j === k ? 1 : 0;
      else suf = w0[e] * bwd[(j + 1) * S + e + 1];
      if (suf === 0) continue;
      let P = 1;
      for (let t = s; t < e; t++) { P *= w1[t]; if (P === 0) break; }
      const base = pre * suf * P;
      for (let c = s; c < e; c++) {
        if (w1[c] > 0) msg1[c] += base / w1[c];
        else {
          let q = pre * suf;
          for (let t = s; t < e; t++) { if (t !== c) { q *= w1[t]; if (q === 0) break; } }
          msg1[c] += q;
        }
      }
    }
  }
  for (let c = 0; c < L; c++) {
    const s = msg0[c] + msg1[c];
    if (s > 0) { msg0[c] /= s; msg1[c] /= s; }
    else { msg0[c] = 0.5; msg1[c] = 0.5; }
  }
  return Z;
}
// Exact propagation. 'S' solved, 'C' contradiction, 'T' stuck, 'b' over budget.
// NOTE: complete lines (no unknowns) are still verified via lineDP — skipping
// them lets a wrong branch complete a line undetected (false 'S').
function pg(P, g, st) {
  const { W, H, rows, cols } = P;
  const rD = st.rD, cD = st.cD;
  rD.fill(1); cD.fill(1);
  const rb = st.rb, cb = st.cb;
  const w0 = st.w0, w1 = st.w1;
  for (;;) {
    let more = false;
    for (let t = 0; t < 2; t++) {
      const rw = t === 0, n = rw ? H : W, m = rw ? W : H;
      const dirty = rw ? rD : cD, other = rw ? cD : rD;
      const buf = rw ? rb : cb, out = st.out, clues = rw ? rows : cols;
      for (let i = 0; i < n; i++) {
        if (!dirty[i]) continue;
        dirty[i] = 0;
        for (let j = 0; j < m; j++) buf[j] = g[rw ? i * W + j : j * W + i];
        for (let j = 0; j < m; j++) { w0[j] = buf[j] !== F ? 1 : 0; w1[j] = buf[j] !== E ? 1 : 0; }
        st.wk += m;
        if (st.wk > st.wb) return 'b';
        if (lineDP(clues[i], w0, w1, m, 0, st) === 0) return 'C';
        for (let j = 0; j < m; j++) {
          if (out[j] !== U && out[j] !== buf[j]) { g[rw ? i * W + j : j * W + i] = out[j]; other[j] = 1; more = true; }
        }
      }
    }
    if (!more) break;
  }
  for (let i = 0; i < g.length; i++) if (g[i] === U) return 'T';
  return 'S';
}
// Damped synchronous loopy BP. Updates rM/cM in place. Returns false on infeasible/budget.
function bp(P, g, st, iters, damp) {
  const { W, H, rows, cols } = P;
  const rM = st.rM, cM = st.cM, nM = st.nM;
  const w0 = st.w0, w1 = st.w1;
  for (let it = 0; it < iters; it++) {
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) {
        const c = y * W + x;
        if (g[c] === F) { w0[x] = 0; w1[x] = 1; }
        else if (g[c] === E) { w0[x] = 1; w1[x] = 0; }
        else { w0[x] = cM[2 * (x * H + y)]; w1[x] = cM[2 * (x * H + y) + 1]; }
      }
      st.wk += W;
      if (lineDP(rows[y], w0, w1, W, 1, st) === 0) return false;
      for (let x = 0; x < W; x++) {
        const idx = 2 * (y * W + x);
        nM[idx] = (1 - damp) * rM[idx] + damp * st.msg0[x];
        nM[idx + 1] = (1 - damp) * rM[idx + 1] + damp * st.msg1[x];
      }
    }
    rM.set(nM.subarray(0, 2 * W * H));
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) {
        const c = y * W + x;
        if (g[c] === F) { w0[y] = 0; w1[y] = 1; }
        else if (g[c] === E) { w0[y] = 1; w1[y] = 0; }
        else { w0[y] = rM[2 * (y * W + x)]; w1[y] = rM[2 * (y * W + x) + 1]; }
      }
      st.wk += H;
      if (lineDP(cols[x], w0, w1, H, 1, st) === 0) return false;
      for (let y = 0; y < H; y++) {
        const idx = 2 * (x * H + y);
        nM[idx] = (1 - damp) * cM[idx] + damp * st.msg0[y];
        nM[idx + 1] = (1 - damp) * cM[idx + 1] + damp * st.msg1[y];
      }
    }
    cM.set(nM.subarray(0, 2 * W * H));
    if (st.wk > st.wb) return false;
  }
  return true;
}
// Branch pick: most confident row/col-agreeing cell. Falls back to first unknown
// when BP gives no information (else false 'C').
function pick(P, g, st) {
  const { W, H } = P;
  const rM = st.rM, cM = st.cM;
  let best = -1, bestConf = -1, bestVal = F, bestB = 0.5;
  for (let c = 0; c < g.length; c++) {
    if (g[c] !== U) continue;
    const y = (c / W) | 0, x = c % W;
    const r0 = rM[2 * c], r1 = rM[2 * c + 1], c0 = cM[2 * (x * H + y)], c1 = cM[2 * (x * H + y) + 1];
    const rb = r1 / (r0 + r1), cb = c1 / (c0 + c1);
    const agree = (rb > 0.5 && cb > 0.5) || (rb < 0.5 && cb < 0.5);
    const conf = agree ? Math.min(Math.abs(rb - 0.5), Math.abs(cb - 0.5)) : -1;
    const b = (rb * cb) / (rb * cb + (1 - rb) * (1 - cb));
    if (conf > bestConf || (conf === bestConf && Math.abs(b - 0.5) > Math.abs(bestB - 0.5))) {
      bestConf = conf; best = c; bestB = b; bestVal = b > 0.5 ? F : E;
    }
  }
  if (best < 0) { for (let c = 0; c < g.length; c++) if (g[c] === U) return [c, F]; return null; }
  return [best, bestVal];
}
function search(P, g, st, depth) {
  const s = pg(P, g, st);
  if (s !== 'T') return s;
  if (st.wk > st.wb) return 'b';
  if (++st.nd > st.nb) return 'b';
  const iters = depth === 0 ? 15 : 1;
  bp(P, g, st, iters, 0.5);
  if (st.wk > st.wb) return 'b';
  const pk = pick(P, g, st);
  if (!pk) return 'C';
  const [cell, first] = pk;
  const other = first === F ? E : F;
  for (const v of [first, other]) {
    const g2 = g.slice();
    g2[cell] = v;
    const rM2 = st.rM.slice(), cM2 = st.cM.slice();
    const st2 = { ...st, rM: rM2, cM: cM2 };
    const r = search(P, g2, st2, depth + 1);
    st.wk = st2.wk; st.nd = st2.nd;
    if (r === 'S') { g.set(g2); return 'S'; }
    if (r === 'b') return 'b';
  }
  return 'C';
}
function solve(P) {
  const { W, H } = P;
  const cells = W * H;
  const maxL = Math.max(W, H);
  const maxK = Math.max(...P.rows.map((c) => c.length), ...P.cols.map((c) => c.length));
  const st = {
    wk: 0, nd: 0, wb: 20000000, nb: 4000,
    fwd: new Float64Array((maxK + 1) * (maxL + 1)),
    bwd: new Float64Array((maxK + 2) * (maxL + 1)),
    fl: new Float64Array(maxL + 1),
    out: new Int8Array(maxL),
    msg0: new Float64Array(maxL), msg1: new Float64Array(maxL),
    w0: new Float64Array(maxL), w1: new Float64Array(maxL),
    rD: new Uint8Array(H), cD: new Uint8Array(W),
    rb: new Int8Array(W), cb: new Int8Array(H),
    rM: new Float64Array(2 * W * H).fill(0.5),
    cM: new Float64Array(2 * W * H).fill(0.5),
    nM: new Float64Array(2 * W * H),
  };
  const g = new Int8Array(cells);
  const r = search(P, g, st, 0);
  if (process.env.NONO_DEBUG) console.error('solve', W + 'x' + H, '->', r, 'wk=' + st.wk, 'nd=' + st.nd);
  return g;
}
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const P = ps(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const g = solve(P);
  const rows = [];
  for (let y = 0; y < P.H; y++) {
    let line = '';
    for (let x = 0; x < P.W; x++) line += g[y * P.W + x] === F ? '#' : '.';
    rows.push(line);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
}
