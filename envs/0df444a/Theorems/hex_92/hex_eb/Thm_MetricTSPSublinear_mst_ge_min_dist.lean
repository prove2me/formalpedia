-- Prove2me | Theorems.hex_92.hex_eb.Thm_MetricTSPSublinear_mst_ge_min_dist
-- name    : MetricTSPSublinear.mst_ge_min_dist
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:50:07.324001+00:00
-- url     : https://prove2.me/theorems/92eb8dd2-e7b7-4a26-ab8d-47550a0a215c
-- title:
--   Packing bound: $(n-1)\delta\le M$
-- statement:
--   A packing lower bound for the minimum spanning tree: if all distances between distinct points are at least $\delta$, every spanning tree has $n-1$ edges of length at least $\delta$. The MST version of such separation lower bounds is used throughout the estimation of $M$ in Azarmehr–Behnezhad, where well-separated points (nets) witness that $M$ is large (Sections 2, 5; cf. Claim 3.2). It complements `tsp_ge_mst_add_min` ($M+\delta\le\mathrm{TSP}$).
--
--   **Setting.** Let $d$ be a metric on $V=\{0,\dots,n-1\}$ with $n\ge1$, and let $\delta\in\mathbb R$ satisfy $d(u,v)\ge\delta$ for all $u\ne v$. Let $M$ be the minimum spanning tree weight.
--
--   **Claim.**
--   $$(n-1)\,\delta\;\le\;M .$$
--
--   The bound is tight, for example for the uniform metric and the unit path metric, where $\delta=1$ and $M=n-1$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claim 3.2 (Section 3) and separation lower bounds (Sections 2, 5)

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

namespace MetricTSPSublinear

theorem mst_ge_min_dist {n : ℕ} (hn : 1 ≤ n) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (δ : ℝ) (hδ : ∀ u v, u ≠ v → δ ≤ d u v) :
    ((n : ℝ) - 1) * δ ≤ DoublingMST.mstWeight d := by
  sorry

end MetricTSPSublinear
