-- Prove2me | Theorems.hex_a4.hex_54.Thm_MetricTSPSublinear_path_metric_cutLP
-- name    : MetricTSPSublinear.path_metric_cutLP
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:42:57.786132+00:00
-- url     : https://prove2.me/theorems/a454e3f0-5672-4193-95de-a937c37818ad
-- title:
--   Section 2.1.2: the unit path metric has $K=n-1=M$
-- statement:
--   The first example of the technical overview of Azarmehr–Behnezhad (Section 2.1.2): "Let the metric be induced by a path with unit edges. That is, the metric distance between any two vertices is equal to their distance on the path. In this case, the optimal solution of (P) is obtained by setting $x_e=1$ on the path. $K=n-1=M$."
--
--   Here (P) is the Cut LP
--   $$K=\min\Bigl\{\sum_e w_ex_e\ :\ x(\delta(A))\ge1\ (\emptyset\ne A\subsetneq V),\ x\ge0\Bigr\},$$
--   with $w_e=d(u,v)$ for $e=\{u,v\}$.
--
--   **Setting.** Let $n\ge1$ and $V=\{0,1,\dots,n-1\}$ with the path metric $d(i,j)=|i-j|$.
--
--   **Claim.** The Cut LP value of this metric is
--   $$K=n-1 .$$
--
--   The minimum spanning tree is the path itself, of weight $M=n-1$, so this metric attains the upper end of $\frac M2\le K\le M$: it has no shortcuts over the MST.
--
--   **Formalization Note** $K$ is the platform's `cutLP d Finset.univ`: the infimum of the objective over feasible points $x$ indexed by unordered pairs.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.1.2, example 1 (p.4)

import Mathlib
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem path_metric_cutLP (n : ℕ) (hn : 1 ≤ n) :
    cutLP (fun i j : Fin n => |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) Finset.univ = (n : ℝ) - 1 := by sorry

end MetricTSPSublinear
