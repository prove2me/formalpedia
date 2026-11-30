-- Prove2me | Theorems.hex_62.hex_7e.Thm_MetricTSPSublinear_dist_sum_upper
-- name    : MetricTSPSublinear.dist_sum_upper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:59.376053+00:00
-- url     : https://prove2.me/theorems/627e8312-86d1-5b7e-bb9c-0e45f1784be4
-- title:
--   $\sum_{u,v}d(u,v)\le n(n-1)M$
-- statement:
--   Upper bounds on the total pairwise distance in terms of $M$ and $\mathrm{TSP}$. Together with `star_sum_bounds` ($nM\le\sum_{u,v}d(u,v)$), this pins the total distance between $nM$ and $n(n-1)M$. So a distance-sum estimate, the quantity measured by the sampling estimators of Azarmehr–Behnezhad (Section 9; cf. `sample_distance_sum`), determines $M$ only up to a factor $n-1$ on its own. That is why the paper needs finer, scale-sensitive estimates.
--
--   **Setting.** Let $d$ be a metric on $V=\{0,\dots,n-1\}$, with MST weight $M$ and optimal tour cost $\mathrm{TSP}$.
--
--   **Claim.**
--
--   1. $$\sum_{u\in V}\sum_{v\in V}d(u,v)\;\le\;n(n-1)\,M.$$
--   2. $$2\sum_{u\in V}\sum_{v\in V}d(u,v)\;\le\;n(n-1)\,\mathrm{TSP}.$$
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 3 (Claims 3.2-3.3) and distance-sum estimators (Section 9)

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

namespace MetricTSPSublinear

theorem dist_sum_upper {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d) :
    ∑ u, ∑ v, d u v ≤ (n : ℝ) * ((n : ℝ) - 1) * DoublingMST.mstWeight d ∧
    2 * ∑ u, ∑ v, d u v ≤ (n : ℝ) * ((n : ℝ) - 1) * MetricTSP.tspOpt d := by
  sorry

end MetricTSPSublinear
