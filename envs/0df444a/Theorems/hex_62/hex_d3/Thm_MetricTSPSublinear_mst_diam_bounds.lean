-- Prove2me | Theorems.hex_62.hex_d3.Thm_MetricTSPSublinear_mst_diam_bounds
-- name    : MetricTSPSublinear.mst_diam_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:20:23.929227+00:00
-- url     : https://prove2.me/theorems/62d35a92-f259-5f58-93cb-6881eb11de49
-- title:
--   $d(u,v)\le M\le(n-1)D$
-- statement:
--   The MST weight is sandwiched between any single distance and $(n-1)$ times the diameter. These are the MST counterparts of the scale bounds `tsp_diam_bounds` ($2d(u,v)\le\mathrm{TSP}\le nD$) and `cutLP_le_card_diam`. They fix the range in which Azarmehr–Behnezhad's distance discretization and scale guessing operate (Sections 3 and 8).
--
--   **Setting.** Let $d$ be a metric on $V=\{0,\dots,n-1\}$ with $n\ge1$, and let $M$ be its minimum spanning tree weight.
--
--   **Claim.**
--
--   1. For all $u,v\in V$,
--   $$d(u,v)\le M.$$
--   2. If $d(u,v)\le D$ for all $u,v$, then
--   $$M\le(n-1)\,D.$$
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claim 3.2 (Section 3) and scale ranges for discretization (Section 8)

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

namespace MetricTSPSublinear

theorem mst_diam_bounds {n : ℕ} (hn : 1 ≤ n) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d) :
    (∀ u v : Fin n, d u v ≤ DoublingMST.mstWeight d) ∧
    ∀ D : ℝ, (∀ u v : Fin n, d u v ≤ D) → DoublingMST.mstWeight d ≤ ((n : ℝ) - 1) * D := by
  sorry

end MetricTSPSublinear
