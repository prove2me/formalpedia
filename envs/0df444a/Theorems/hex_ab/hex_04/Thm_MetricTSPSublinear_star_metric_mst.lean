-- Prove2me | Theorems.hex_ab.hex_04.Thm_MetricTSPSublinear_star_metric_mst
-- name    : MetricTSPSublinear.star_metric_mst
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:45:51.732128+00:00
-- url     : https://prove2.me/theorems/ab04319f-3c67-5fde-a6ae-e9893ed7646b
-- title:
--   Star metrics: $M=\sum_v r_v+(n-2)\min_v r_v$
-- statement:
--   The minimum spanning tree weight of a star-type metric. Together with `cutLP_star` ($K=\sum_vr_v$) and `star_metric_tsp` ($\mathrm{TSP}=2\sum_vr_v$), this gives all three quantities of Claims 3.2–3.3 of Azarmehr–Behnezhad explicitly on this family. In particular, the upper bound $\mathrm{TSP}\le M+K$ of Claim 3.3 has slack exactly $(n-2)\min_vr_v$.
--
--   **Setting.** Let $d$ be a metric on $V=\{0,\dots,n-1\}$ with $n\ge2$. Suppose there are radii $r_v\ge0$ with
--   $$d(u,v)=r_u+r_v\qquad(u\ne v),$$
--   as for the leaves of a weighted star. Let $c$ be a point of minimum radius, $r_c=\min_vr_v$.
--
--   **Claim.**
--   $$M=\sum_{v}r_v+(n-2)\,r_c .$$
--
--   The minimum is attained by the star centred at $c$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claims 3.2-3.3 (Section 3, p.11)

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

namespace MetricTSPSublinear

theorem star_metric_mst {n : ℕ} (hn : 2 ≤ n) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (r : Fin n → ℝ) (hr : ∀ v, 0 ≤ r v) (hstar : ∀ u v, u ≠ v → d u v = r u + r v)
    (c : Fin n) (hc : ∀ v, r c ≤ r v) :
    DoublingMST.mstWeight d = ∑ v, r v + ((n : ℝ) - 2) * r c := by
  sorry

end MetricTSPSublinear
