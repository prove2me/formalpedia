-- Prove2me | Theorems.hex_bc.hex_ce.Thm_MetricTSPSublinear_cutLP_attained
-- name    : MetricTSPSublinear.cutLP_attained
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:00:43.794132+00:00
-- url     : https://prove2.me/theorems/bcce9d01-a479-5bcc-9cea-cd5827b03a80
-- title:
--   The Cut LP minimum is attained, by a solution in $[0,1]$
-- statement:
--   Attainment of the Cut LP optimum. Azarmehr–Behnezhad write the Cut LP (P) of Section 2.1.1 as a minimum, "$K=\min\{\sum_e w_ex_e\mid x(\delta(A))\ge1\ (\emptyset\ne A\subsetneq V),\ x\ge0\}$". Section 4.2 uses its induced values: "$K(S)$ is the optimal value of the Cut LP on the metric induced by a vertex set $S$". This theorem shows the minimum is attained, by a solution with all entries at most $1$.
--
--   **Setting.** $d$ is a metric on $V=\{0,\dots,n-1\}$ and $S\subseteq V$. $K(S)$ is defined on the platform as the infimum of the objective over feasible points of (P) on $S$.
--
--   **Claim.** There is a feasible point $x^\ast$ of (P) on $S$ with
--   $$0\le x^\ast_e\le1\ \text{ for every pair }e,\qquad\text{and}\qquad \sum_{e\in\binom S2}d(e)\,x^\ast_e=K(S).$$
--
--   So the infimum defining $K(S)$ is a genuine minimum, as the paper's notation $\min$ presumes. Moreover, some optimal solution never puts more than one unit on a pair.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.1.1 Cut LP (P) written as a min (p.2); Section 4.2 induced value K(S) (p.14)

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem cutLP_attained {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S : Finset (Fin n)) :
    ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible S x ∧ (∀ e, x e ≤ 1) ∧
      cutLP d S = ∑ e ∈ pairsIn S, DoublingMST.edgeCost d e * x e := by sorry

end MetricTSPSublinear
