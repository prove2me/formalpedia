-- Prove2me | Theorems.hex_57.hex_aa.Thm_ChenCapacityTerminals_Exact_Guide_merged_outtree_depth
-- name    : ChenCapacityTerminals.Exact.Guide.merged_outtree_depth
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:57:03.893307+00:00
-- url     : https://prove2.me/theorems/57aaa4b2-1d5e-5326-8ab2-357844f43a24
-- title:
--   Section 2.3: child outtrees plus virtual edges $u\to\mathrm{rep}(C)$ form an outtree rooted at $\mathrm{rep}(H)$
-- statement:
--   This is the induction step in building the guide tree of Section 2.3 ("Charging entries of a guide tree").
--
--   Within a merge node with children $C_i$ (each vertex $v$ lies in child $\mathrm{part}(v)$):
--
--   - each child carries a spanning outtree rooted at its representative $\mathrm{rep}(C)$, given by local parents that stay in the child and strictly decrease a local depth $\mathrm{ld}<N$;
--   - the SCC on the children has a spanning outtree rooted at the heavy child $H$, given by quotient parents $\mathrm{qpar}$ that strictly decrease a quotient depth $\mathrm{qd}$;
--   - each selected quotient edge into a child $C\ne H$ has a witness $\mathrm{wit}(C)$ in its quotient parent.
--
--   Define the merged parent: the representative of a non-heavy child $C$ points to $\mathrm{wit}(C)$ (the virtual edge $u\to\mathrm{rep}(C)$), and every other vertex keeps its local parent. Then, with the depth
--   $$\mathrm{dep}(v)=\mathrm{qd}(\mathrm{part}(v))\cdot N+\mathrm{ld}(v),$$
--   every vertex $v\ne\mathrm{rep}(H)$ satisfies $\mathrm{dep}(\mathrm{par}(v))<\mathrm{dep}(v)$. Hence the merged parent map has no cycles and every vertex reaches $\mathrm{rep}(H)$. That is, it is a spanning outtree of the merged part rooted at its inherited representative.
--
--   In the paper: "In the SCC on its children, take any spanning outtree rooted at the heavy child. For a selected quotient edge into child $C$ with witness $u$ in its predecessor child, add the virtual edge $u\to\mathrm{rep}(C)$ to the union of the child trees. Induction gives a spanning outtree of the merged part rooted at its inherited representative."
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2.3, first paragraph: 'take any spanning outtree rooted at the heavy child. For a selected quotient edge into child C with witness u in its predecessor child, add the virtual edge u → rep(C) to the union of the child trees. Induction gives a spanning outtree of the merged part rooted at its inherited representative.'

import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Guide

theorem merged_outtree_depth {V ι : Type} [DecidableEq V] [DecidableEq ι] (part : V → ι) (rep : ι → V)
    -- each child carries a spanning outtree rooted at its representative:
    -- local parents stay in the child and strictly decrease a local depth below N
    (lpar : V → V) (ld : V → ℕ) (N : ℕ)
    (hlpart : ∀ v, v ≠ rep (part v) → part (lpar v) = part v)
    (hldec : ∀ v, v ≠ rep (part v) → ld (lpar v) < ld v) (hlN : ∀ v, ld v < N)
    -- the quotient on children has a spanning outtree rooted at the heavy child H
    (H : ι) (qpar : ι → ι) (qd : ι → ℕ) (hqdec : ∀ i, i ≠ H → qd (qpar i) < qd i)
    -- each selected quotient edge into child i comes with a witness in its quotient parent
    (wit : ι → V) (hwit : ∀ i, part (wit i) = qpar i) :
    -- the merged parent: a non-heavy child's representative points to its witness
    let par : V → V := fun v =>
      if v = rep (part v) ∧ part v ≠ H then wit (part v) else lpar v
    let dep : V → ℕ := fun v => qd (part v) * N + ld v
    -- every vertex other than rep H strictly decreases the merged depth: no cycles, and every
    -- vertex reaches rep H, so par is a spanning outtree rooted at the inherited representative
    ∀ v, v ≠ rep H → dep (par v) < dep v := by sorry

end ChenCapacityTerminals.Exact.Guide
