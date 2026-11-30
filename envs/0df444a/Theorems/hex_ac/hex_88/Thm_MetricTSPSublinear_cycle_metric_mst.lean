-- Prove2me | Theorems.hex_ac.hex_88.Thm_MetricTSPSublinear_cycle_metric_mst
-- name    : MetricTSPSublinear.cycle_metric_mst
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:54:47.828402+00:00
-- url     : https://prove2.me/theorems/ac88acfd-b714-5334-8a6d-2f3fa78e4baf
-- title:
--   Cycle metric: $M=n-1$
-- statement:
--   The minimum spanning tree weight of the cycle metric. Together with `cycle_metric_cutLP` ($K=n/2$) and `cycle_metric_tsp` ($\mathrm{TSP}=n$), this determines all three quantities of Claims 3.2–3.3 of Azarmehr–Behnezhad on the cycle: $M=n-1$, $K=n/2$, $\mathrm{TSP}=n$. So the lower bound $\max(M,2K)=n$ of Claim 3.3 is attained, while the upper bound $M+K=\tfrac{3n}{2}-1$ is not.
--
--   **Setting.** For $n\ge3$, let $c(i,j)=\min\bigl(|i-j|,\,n-|i-j|\bigr)$ be the shortest-arc distance on the cycle $\{0,\dots,n-1\}$, and let $M$ be its minimum spanning tree weight.
--
--   **Claim.**
--   $$M=n-1 .$$
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claims 3.2-3.3 (Section 3, p.11)

import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

namespace MetricTSPSublinear

theorem cycle_metric_mst (n : ℕ) (hn : 3 ≤ n) :
    DoublingMST.mstWeight (fun i j : Fin n =>
        min |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ((n : ℝ) - |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|)) = (n : ℝ) - 1 := by
  sorry

end MetricTSPSublinear
