// Numerical test of the open statements of the TSQ reduction of `TopStart'`
// (OmegaY/Official/Classification/Proofs/TSQ*.lean).
//
// Usage: node tsq-open.cjs [--copies 1,2,3] [--maxnodes N] [--legal MAXLEN,MAXVAL]
//          [--random COUNT,MAXLEN,MAXVAL,SEED] [--skip K] [--take K] [--budget SECONDS]
//          [--maxM N] [--progress K] [SAMPLE.json ...]
// (The SIGTERM handler cannot interrupt a running expansion; use --budget and kill by PID, or the
//  driver tsq-open-driver.cjs, which kills a stalled chunk and excludes the stalled input.)
// --trace-file F: write the index of the current input to F; --json: print the counts as JSON.
//
// Notation (as in top-start-fix.cjs): block i >= 1 of s[n], w = x0 - cr, phi(c) = c (c < cr),
// c + w i (c >= cr), tau the row of the top t of x0. For the top copy u (column X >= x0) of its
// origin o with row o < tau: l = leg(o), pa = hAM(M, l, row o), pe = hAM(R, phi(l), row u).
//
// Checked statements (the four parts of TopStartFixParts.lean and the TSQ open statements):
//   part TopStartLoRootW, StartRootTopUp, TopStartPaOUp, TopStartCutRight: as in top-start-fix.cjs.
//   CutTopGap : u a gap copy, l > cr: every gap copy of pa in the copied column l of block i is at
//               or below the row of u.
//   BiTopLow  : l = cr, o+ below tau, pa+ at or above tau: every node of B_i = cr + w i below tau
//               is at or below the row of u.
//   AscUp     : (about M(s) alone; checked here on every node o of the columns (cr, x0] of M(s),
//               not only at the instances) o below tau with leg l > cr, a node of l at the row C
//               of o, a node o+ above o below tau and a node of cr at the row C: if the column l
//               passes the ascension test of C, so does the column x.
//   RootValue : (about M(s) alone) in the setting of AscUp with a zero finite coefficient of C, if
//               the column l passes the ascension test of C, v(cr, C) < v(o).
'use strict';
const fs = require('fs');
const O = require('./omegay-trace.cjs');
const {cmp, jump, show, expandMountain, norm} = O;

const args = process.argv.slice(2);
let copies = [1, 2, 3], maxNodes = 800, skip = 0, take = Infinity, budget = Infinity, maxM = Infinity, progress = 0, traceFile = null, jsonOut = false;
const inputs = [];
const rngF = seed => () => { seed = (seed + 0x6D2B79F5) | 0; let t = seed; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
for (let a = 0; a < args.length; a++) {
  if (args[a] === '--copies') copies = args[++a].split(',').map(Number);
  else if (args[a] === '--maxnodes') maxNodes = Number(args[++a]);
  else if (args[a] === '--skip') skip = Number(args[++a]);
  else if (args[a] === '--take') take = Number(args[++a]);
  else if (args[a] === '--budget') budget = Number(args[++a]) * 1000;
  else if (args[a] === '--maxM') maxM = Number(args[++a]);
  else if (args[a] === '--progress') progress = Number(args[++a]);
  else if (args[a] === '--trace-file') traceFile = args[++a];
  else if (args[a] === '--json') jsonOut = true;
  else if (args[a] === '--legal') {
    const [K, V] = args[++a].split(',').map(Number);
    const rec = s => { if (s.length >= 2) inputs.push(s.slice()); if (s.length === K) return; for (let v = 1; v <= V; v++) { s.push(v); rec(s); s.pop(); } };
    rec([1]);
  } else if (args[a] === '--random') {
    const [count, maxLen, maxVal, seed] = args[++a].split(',').map(Number);
    const rnd = rngF(seed);
    for (let t = 0; t < count; t++) { const len = 2 + Math.floor(rnd() * (maxLen - 1)), s = [1]; while (s.length < len) s.push(1 + Math.floor(rnd() * maxVal)); inputs.push(s); }
  } else for (const s of JSON.parse(fs.readFileSync(args[a], 'utf8'))) inputs.push(s);
}

const same = (a, b) => !!a && !!b && a.c === b.c && a.k === b.k;
const above = (A, z) => A[z.c][z.k + 1] || null;
const rawParent = (A, z) => { const v = above(A, z); return v && v.pc >= 0 ? A[v.pc][v.pk] : null; };
const isCut = v => !!v.prov && v.prov.kind === 'clean' && !!v.prov.ib;
const hAM = (A, l, row) => { let p = null; for (const q of A[l]) if (cmp(q.row, row) <= 0) p = q; return p; };
const leg = u => u.k > 0 ? u.pc : u.c - 1;
const coef = (a, k) => a[k] || 0;
const nodeAt = (M, c, row) => (M[c] || []).find(n => cmp(n.row, row) === 0) || null;
const rowParent = (M, n) => { const up = M[n.c][n.k + 1]; if (!up || up.pc < 0) return null; const p = M[up.pc][up.pk]; return cmp(p.row, n.row) === 0 ? p : null; };
const ascT = (M, x, cr, C) => { const ref = coef(C, 0) > 0 ? norm([coef(C, 0) - 1, ...C.slice(1)]) : C; let a = nodeAt(M, x, ref); while (a && a.c > cr) a = rowParent(M, a); return !!a && a.c === cr; };
const nm = z => z ? `(${z.c},${z.k}:${show(z.row)}${z.prov ? '|' + z.prov.kind[0] + (z.prov.ib ? '!' : '') : ''})` : 'null';

const stat = {}, ex = {};
const bump = (k, msg) => { stat[k] = (stat[k] || 0) + 1; if (msg && (ex[k] = ex[k] || []).length < 3) ex[k].push(msg); };
const res = (name, ok, msg) => bump(`${name} ${ok ? 'ok' : 'FAIL'}`, ok ? null : msg);
const t0 = Date.now(); let expansions = 0, seqs = 0, taken = 0;
const dump = head => { console.log(`${head}sequences ${seqs}, expansions ${expansions}, ${(Date.now() - t0) / 1000}s`); for (const k of Object.keys(stat).sort()) { console.log(String(stat[k]).padStart(10), k); for (const m of ex[k] || []) console.log('            e.g.', m); } };
process.on('SIGTERM', () => { dump(`=== stopped by SIGTERM (partial, inputs #${skip + 1}..#${skip + taken}): `); process.exit(0); });

const seen = new Set();
for (const s of inputs.slice(skip, skip + take)) {
  if (Date.now() - t0 > budget) { bump('budget reached; inputs not taken'); break; }
  if (progress && taken % progress === 0) dump(`--- progress (input #${skip + taken}): `);
  taken++;
  if (traceFile) fs.writeFileSync(traceFile, String(skip + taken - 1));
  const key = s.join(','); if (seen.has(key) || s.length < 2 || s[s.length - 1] === 1) continue; seen.add(key); seqs++;
  // AscUp on M(s) alone
  let M0; try { M0 = O.mountain(s); } catch (e) { M0 = null; }
  if (M0 && M0.reduce((a, c) => a + c.length, 0) > maxM) { bump('skipped (M(s) larger than --maxM)'); continue; }
  if (M0) {
    const x0 = s.length - 1, t = M0[x0][M0[x0].length - 1];
    if (t.pc >= 0) {
      const cr = t.pc, tau = t.row;
      for (let x = cr + 1; x <= x0; x++) for (const o of M0[x]) {
        if (cmp(o.row, tau) >= 0) continue;
        const l = leg(o); if (l <= cr) continue; const C = o.row;
        if (!nodeAt(M0, l, C) || !nodeAt(M0, cr, C)) continue;
        const op = M0[x][o.k + 1]; if (!op || cmp(op.row, tau) >= 0) continue;
        res('AscUp', !ascT(M0, l, cr, C) || ascT(M0, x, cr, C), `(${s}) o=(${x},${o.k}:${show(C)}) l=${l} cr=${cr}`);
        if (coef(C, 0) === 0 && ascT(M0, l, cr, C)) {
          const g = nodeAt(M0, cr, C);
          res('RootValue', g.value < o.value, `(${s}) o=(${x},${o.k}:${show(C)}) v(o)=${o.value} v(g)=${g.value} cr=${cr}`);
        }
      }
    }
  }
  for (const n of copies) {
    let r; try { r = expandMountain(s, n); } catch (e) { bump('expansion error', `(${s})[${n}]`); continue; }
    if (!r.root) continue;
    if (r.R.reduce((a, c) => a + c.length, 0) > maxNodes) { bump('skipped (output larger than --maxnodes)'); break; }
    expansions++;
    const {M, R} = r, x0 = s.length - 1, tt = M[x0][M[x0].length - 1], cr = tt.pc, w = x0 - cr, tau = tt.row;
    const phi = (c, i) => c < cr ? c : c + w * i;
    const inner = (u, i) => !!u && u.i === i && u.x !== x0 && u.x > cr && u.x < x0;
    const topCopy = (i, z) => { const X = z.c + w * i; let T = null; if (R[X]) for (const v of R[X]) if (v.i === i && v.prov && same(v.prov.src, z)) T = v; return T; };
    const isTop = (i, Z, z) => { const T = topCopy(i, z); return !!T && same(T, Z) && (cmp(z.row, tau) < 0 || cmp(Z.row, z.row) === 0); };
    const isCopyN = (i, u, m) => inner(u, i) && u.c === m.c + w * i && !!u.prov && same(u.prov.src, m) && (!isCut(u) || !rawParent(M, m));
    const rel = (i, u, m) => isCopyN(i, u, m) || (m.c > cr && m.c < x0 && isTop(i, u, m));
    for (let X = x0; X < R.length; X++) for (const u of R[X]) {
      const i = u.i; if (!i || !u.prov) continue; const o = u.prov.src;
      let T = null; for (const v of R[X]) if (v.prov && same(v.prov.src, o)) T = v; if (!same(T, u)) continue;
      const la = leg(o); if (la < 0) continue; if (cmp(o.row, tau) >= 0) continue;
      const pe = hAM(R, phi(la, i), u.row), pa = hAM(M, la, o.row); if (!pe || !pa) { bump('  a lookup is missing (premise false)'); continue; }
      const op = above(M, o); const opLow = !!op && cmp(op.row, tau) < 0;
      const where = `(${s})[${n}] X=${X} u=${nm(u)} o=${nm(o)} o+=${nm(op)} pa=${nm(pa)} pe=${nm(pe)}`;
      if (la === cr) {
        let ok = pe.c === cr + w * i; const b = rawParent(M, pa);
        if (ok && b) { const k = jump(pa.row, b.row); let v = pe, found = same(v, b); for (;;) { if (found) break; const p = rawParent(R, v); if (!p || jump(v.row, p.row) > k || p.c >= v.c) break; v = p; if (same(v, b)) found = true; } ok = found; }
        res('part TopStartLoRootW', ok, where);
        const pap = above(M, pa);
        if (opLow && pap && cmp(pap.row, tau) >= 0) {
          const pep = above(R, pe);
          res('part StartRootTopUp (non-vacuous)', !!pep && cmp(pep.row, pap.row) === 0, where);
          res('BiTopLow', R[cr + w * i].every(v => cmp(v.row, tau) >= 0 || cmp(v.row, u.row) <= 0), where);
        }
      }
      if (la > cr) {
        const paO = cmp(pa.row, o.row) === 0;
        if (!isCut(u) && paO && opLow) res('part TopStartPaOUp', isTop(i, pe, pa), where);
        if (isCut(u)) {
          res('part TopStartCutRight [Rel]', rel(i, pe, pa), where);
          res('part TopStartCutRight [Top, also without HasAboveLow]', isTop(i, pe, pa), where);
          res('CutTopGap', R[phi(la, i)].filter(v => v.prov && same(v.prov.src, pa) && isCut(v)).every(v => cmp(v.row, u.row) <= 0), where);
        }
      }
    }
  }
}
if (jsonOut) console.log(JSON.stringify({seqs, expansions, taken, stat, ex}));
else dump(`=== final (inputs #${skip + 1}..#${skip + taken} of the list): `);
