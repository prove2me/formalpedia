-- Prove2me | Theorems.hex_d9.hex_82.Thm_MetricTSPSublinear_tsp_ge_mst_add_min
-- name    : MetricTSPSublinear.tsp_ge_mst_add_min
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:02:33.245023+00:00
-- url     : https://prove2.me/theorems/d982acb2-66a4-5407-acfa-9ad72bef6316
-- title:
--   $M+\delta\le\mathrm{TSP}$ (minimum distance $\delta$)
-- statement:
--   A sharpening of the lower bound $M\le\mathrm{TSP}$ in **Claim 3.3** of Azarmehr–Behnezhad ("$\max(M,2K)\le\mathrm{TSP}\le M+K$"). Deleting one edge from an optimal tour leaves a Hamiltonian path, which is a spanning tree, so the deleted edge is pure surplus over $M$.
--
--   **Setting.** Let $d$ be a metric on $V=\{0,\dots,n-1\}$ with $n\ge2$. Let $M$ be the minimum spanning tree weight and $\mathrm{TSP}$ the optimal tour length. Let $\delta$ be a lower bound on all distances between distinct points: $d(u,v)\ge\delta$ for $u\ne v$.
--
--   **Claim.**
--   $$M+\delta\;\le\;\mathrm{TSP}.$$
--
--   The bound is tight. For the uniform metric ($d\equiv1$ off the diagonal) and the cycle metric, $M=n-1$, $\delta=1$ and $\mathrm{TSP}=n$ (see `uniform_metric_tsp` and `cycle_metric_tsp`).
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claim 3.3 (Section 3, p.11; lower bound M <= TSP)

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

namespace MetricTSPSublinear

theorem tsp_ge_mst_add_min {n : ℕ} (hn : 2 ≤ n) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (δ : ℝ) (hδ : ∀ u v, u ≠ v → δ ≤ d u v) :
    DoublingMST.mstWeight d + δ ≤ MetricTSP.tspOpt d := by
  sorry

end MetricTSPSublinear
