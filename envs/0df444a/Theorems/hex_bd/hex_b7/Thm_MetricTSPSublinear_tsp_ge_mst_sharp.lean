-- Prove2me | Theorems.hex_bd.hex_b7.Thm_MetricTSPSublinear_tsp_ge_mst_sharp
-- name    : MetricTSPSublinear.tsp_ge_mst_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:57:26.231017+00:00
-- url     : https://prove2.me/theorems/bdb793a8-57f5-5a5b-9541-5429407b884d
-- title:
--   Sharp MST lower bound: $nM\le(n-1)\,\mathrm{TSP}$
-- statement:
--   A sharp form of the lower bound $M\le\mathrm{TSP}$ in **Claim 3.3** of Azarmehr–Behnezhad ("$\max(M,2K)\le\mathrm{TSP}\le M+K$").
--
--   **Setting.** Let $d$ be a metric on $n\ge2$ points, with minimum spanning tree weight $M$ and optimal tour length $\mathrm{TSP}$.
--
--   **Claim.**
--   $$n\cdot M\;\le\;(n-1)\cdot\mathrm{TSP},\qquad\text{that is,}\qquad \mathrm{TSP}\ge\frac{n}{n-1}\,M .$$
--
--   The constant $\frac{n}{n-1}$ is best possible: the uniform metric has $M=n-1$ and $\mathrm{TSP}=n$ (`uniform_metric_tsp`). The statement refines both halves of the lower bound in Claim 3.3 at once, since it follows from $2K\le\mathrm{TSP}$ and the sharp form $nM\le2(n-1)K$ of Claim 3.2.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claims 3.2 and 3.3 (Section 3, p.11)

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

namespace MetricTSPSublinear

theorem tsp_ge_mst_sharp {n : ℕ} (hn : 2 ≤ n) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d) :
    (n : ℝ) * DoublingMST.mstWeight d ≤ ((n : ℝ) - 1) * MetricTSP.tspOpt d := by
  sorry

end MetricTSPSublinear
