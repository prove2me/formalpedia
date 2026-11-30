-- Prove2me | Theorems.hex_8c.hex_78.Thm_MetricTSPSublinear_sum_metric_superadd
-- name    : MetricTSPSublinear.sum_metric_superadd
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:46:20.597683+00:00
-- url     : https://prove2.me/theorems/8c7877cd-ea38-514c-bc2d-e2b0adf3694c
-- title:
--   $M$, $K$, $\mathrm{TSP}$ are superadditive in the metric
-- statement:
--   Superadditivity of $M$, $K$ and $\mathrm{TSP}$ under sums of metrics. Each of the three quantities is an infimum, over a feasible set that does not depend on the metric, of an objective that is linear in the metric. Hence, for metrics $d_1,d_2$,
--   $$\Phi(d_1)+\Phi(d_2)\le\Phi(d_1+d_2)\qquad\text{for }\Phi\in\{M,\;K(S),\;\mathrm{TSP}\}.$$
--   In the layer-cake view of Claim 3.2 of Azarmehr–Behnezhad (cf. `claim_3_2_layer_cake`), a metric is a sum of simpler threshold pieces. Superadditivity is the direction that lower-bounds $K$, $M$ or $\mathrm{TSP}$ of the whole metric by the sum over its pieces.
--
--   **Setting.** Let $d_1,d_2$ be metrics on $V=\{0,\dots,n-1\}$ and let $S\subseteq V$. Write $d_1+d_2$ for the pointwise sum.
--
--   **Claim.**
--
--   1. $M(d_1)+M(d_2)\le M(d_1+d_2)$.
--   2. $K_{d_1}(S)+K_{d_2}(S)\le K_{d_1+d_2}(S)$.
--   3. $\mathrm{TSP}(d_1)+\mathrm{TSP}(d_2)\le\mathrm{TSP}(d_1+d_2)$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claim 3.2 (Section 3, layer-cake decomposition of the metric) and Claim 3.3

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem sum_metric_superadd {n : ℕ} (d₁ d₂ : Fin n → Fin n → ℝ) (h₁ : DoublingMST.IsMetric d₁)
    (h₂ : DoublingMST.IsMetric d₂) (S : Finset (Fin n)) :
    DoublingMST.mstWeight d₁ + DoublingMST.mstWeight d₂ ≤
      DoublingMST.mstWeight (fun u v => d₁ u v + d₂ u v) ∧
    cutLP d₁ S + cutLP d₂ S ≤ cutLP (fun u v => d₁ u v + d₂ u v) S ∧
    MetricTSP.tspOpt d₁ + MetricTSP.tspOpt d₂ ≤ MetricTSP.tspOpt (fun u v => d₁ u v + d₂ u v) := by
  sorry

end MetricTSPSublinear
