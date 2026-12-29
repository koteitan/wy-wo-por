// Numerical test of the proof of LowerPairsLeft from LiftLegRight
// (OmegaY/Official/Recon/JumpLawLowerLeftProof*.lean).
//
// Usage: node lower-left-lift.cjs [--copies 1,2,3] [--legal MAXLEN,MAXVAL]
//                                 [--random COUNT,MAXLEN,MAXVAL,SEED] [--seq 1,3,9,11,9]
//                                 [--budget SECONDS] [SAMPLE.json ...]
//
// For every column X = x + w*i of block i >= 1:
//   Inv       : every item of level >= 2 of the tree is aligned (no cut bottom, source = target)
//               or right-legged (every node of x in its source region has its leg >= cr);
//               at level 1, a plain emit whose source row differs from its row has a source node
//               with leg >= cr (inTree_alignedOrRight).
// For every pair (lam, theta) of consecutive lower nodes of X with theta's leg l < cr,
// theta = bump(lam, e), p the highest row of the column l below theta:
//   JumpLaw   : jump(lam, p) = e (LowerPairsLeft)
//   Source    : theta is a plain emit whose source node u has row theta and leg l (theta_source)
//   Parent    : the parent of u in M(s) has row p (source_edge)
//   Split     : e = 0, or the first item of lam has level e + 1, or lam and theta are emitted by
//               the children j, j + 1 of one item of level e + 2 (the case split of
//               lowerPairsLeft_of_lift)
//   ItemJ     : for e >= 1, the item of level e + 1 on the path of lam is aligned and plain
//               (no clean row, no cut bottom, source = target) (prev_of_aligned)
'use strict';
const T = require('./lower-tree.cjs');
const {O, rkey, expandTree} = T;
const {jump, eq, show, highestBelow, nodeAt} = O;
let budget = Infinity;
const argv0 = process.argv.slice(2);
const bi = argv0.indexOf('--budget');
if (bi >= 0) { budget = Number(argv0[bi + 1]) * 1000; argv0.splice(bi, 2); }
const t0 = Date.now();
const {inputs, copies} = T.inputsFrom(argv0);
const stat = {}, ex = {};
const bump = (k, msg) => { stat[k] = (stat[k] || 0) + 1; if (msg && (ex[k] = ex[k] || []).length < 3) ex[k].push(msg); };
const seen = new Set();
let expansions = 0;
const legOf = (nd, x) => nd.pc >= 0 ? nd.pc : x - 1;
const inReg = (row, R) => { for (let k = R.d - 1; k < Math.max(row.length, R.b.length); k++) if ((row[k] || 0) !== (R.b[k] || 0)) return false; return true; };
for (const s of inputs) {
  const sk = s.join(',');
  if (seen.has(sk) || s.length < 2 || s[s.length - 1] === 1) continue;
  if (Date.now() - t0 > budget) { bump('(budget reached: sequences not processed)'); continue; }
  seen.add(sk);
  for (const n of copies) {
    let r;
    try { r = expandTree(s, n); } catch (err) { bump('expansion error', `(${s})[${n}]`); continue; }
    if (!r) continue;
    expansions++;
    const {M, R, info, x0, cr} = r;
    for (let X = x0; X < R.length; X++) {
      const col = R[X], i = col[0] ? col[0].i : info[X].i;
      if (!info[X] || info[X].i === 0) continue;
      const x = info[X].x;
      // the invariant
      for (const it of info[X].items.values()) {
        const aligned = !it.ib && rkey(it.S) === rkey(it.T);
        if (aligned) { bump('Inv aligned item'); continue; }
        const bad = M[x].filter(nd => inReg(nd.row, it.S) && legOf(nd, x) < cr);
        bump(`Inv right-legged item${bad.length ? ' FAIL' : ''}`,
          bad.length ? `(${s})[${n}] X=${X} S=${it.S.d}:${show(it.S.b)} T=${it.T.d}:${show(it.T.b)} ib=${it.ib}` : null);
      }
      for (const nd of col) {
        if (nd.prov.kind !== 'plain' || eq(nd.prov.src.row, nd.row)) continue;
        const bad = legOf(nd.prov.src, x) < cr;
        bump(`Inv level-1 plain moved emit${bad ? ' FAIL' : ''}`, bad ? `(${s})[${n}] X=${X} row=${show(nd.row)}` : null);
      }
      // the pairs
      const lower = col.filter(nd => nd.prov.kind !== 'upper');
      for (let k = 1; k < lower.length; k++) {
        const lo = lower[k - 1], up = lower[k];
        if (!(up.leg >= 0 && up.leg < cr)) continue;
        const e = jump(lo.row, up.row) - 1;
        const tag = `(${s})[${n}] X=${X} e=${e} lam=${show(lo.row)} theta=${show(up.row)} l=${up.leg}`;
        const p = highestBelow(R, up.leg, up.row);
        const ok = !!p && jump(lo.row, p.row) === e;
        bump(`JumpLaw${ok ? '' : ' FAIL'}`, ok ? null : tag);
        const u = up.prov.kind === 'plain' ? up.prov.src : null;
        const srcOk = !!u && eq(u.row, up.row) && u.pc === up.leg;
        bump(`Source${srcOk ? '' : ' FAIL'}`, srcOk ? null : tag);
        if (srcOk) {
          const par = M[u.pc][u.pk];
          const parOk = !!p && eq(par.row, p.row);
          bump(`Parent${parOk ? '' : ' FAIL'}`, parOk ? null : tag);
        }
        // items on the paths (path[0] = ['L', k]; path[m] = [key of an item, child index])
        const levels = pth => pth.slice(1).map(([key, j]) => ({key, j, it: info[X].items.get(key)}));
        const pl = levels(lo.path), pu = levels(up.path);
        const firstLev = pl.length ? pl[0].it.d : 1;
        let cls;
        if (e === 0) cls = 'e=0';
        else if (firstLev === e + 1) cls = 'first item of lam has level e+1';
        else {
          const a = pl.find(z => z.it.d === e + 2), b = pu.find(z => z.it.d === e + 2);
          cls = a && b && a.key === b.key && b.j === a.j + 1 ? 'siblings j, j+1 under level e+2' : 'NONE FAIL';
        }
        bump(`Split: ${cls}`, cls.endsWith('FAIL') ? tag : null);
        if (e >= 1) {
          // the item of level e + 1 on the path of lam: the child of the level-(e+2) item, or
          // the first item itself
          let J = null;
          if (firstLev === e + 1) J = pl[0].it;
          else { const z = pl.find(z => z.it.d === e + 1); J = z ? z.it : null; }
          const jOk = !!J && !J.C && !J.ib && rkey(J.S) === rkey(J.T);
          bump(`ItemJ${jOk ? '' : ' FAIL'}`, jOk ? null : tag);
        }
      }
    }
  }
}
console.log(`sequences ${seen.size}, expansions ${expansions}, ${((Date.now() - t0) / 1000).toFixed(1)}s`);
for (const k of Object.keys(stat).sort()) {
  console.log(String(stat[k]).padStart(9), k);
  for (const m of ex[k] || []) console.log('            e.g.', m);
}
