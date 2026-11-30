-- Prove2me | Theorems.hex_bb.hex_ab.Thm_MetricTSPSublinear_opt_attained
-- name    : MetricTSPSublinear.opt_attained
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:24:14.688686+00:00
-- url     : https://prove2.me/theorems/bbabb286-242a-5f6f-bf67-c7fc09249bd0
-- title:
--   Optimal tour and MST are attained
-- statement:
--   The optimal tour and the minimum spanning tree are attained: the infima defining $\mathrm{TSP}$ and $M$ in Claims 3.2–3.3 of Azarmehr–Behnezhad are minima. This lets every argument that speaks of "an optimal tour" or "an MST" (for example, deleting the longest edge of an optimal tour, or charging against MST edges) pick a concrete witness. It complements `cutLP_attained` for the Cut LP.
--
--   **Setting.** Let $d$ be any real cost function on $V=\{0,\dots,n-1\}$ with $n\ge1$.
--
--   **Claim.**
--
--   1. There is a tour $\pi$ with $\mathrm{cost}(\pi)=\mathrm{TSP}(d)$.
--   2. There is a spanning tree $T$ of the complete graph on $V$ with $w_d(T)=M(d)$.
--
--   **Formalization Note.** No metric assumption is needed. Both infima range over finite nonempty sets: permutations of $V$, and spanning trees (which exist for $n\ge1$).
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claims 3.2-3.3 (Section 3, p.11)

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

namespace MetricTSPSublinear

theorem opt_attained {n : ℕ} (hn : 1 ≤ n) (d : Fin n → Fin n → ℝ) :
    (∃ π : Equiv.Perm (Fin n), MetricTSP.tourCost d π = MetricTSP.tspOpt d) ∧
      ∃ T : Finset (Sym2 (Fin n)), (DoublingMST.completeGraph n).IsSpanningTree T ∧
        DoublingMST.treeWeight d T = DoublingMST.mstWeight d := by
  sorry

end MetricTSPSublinear
