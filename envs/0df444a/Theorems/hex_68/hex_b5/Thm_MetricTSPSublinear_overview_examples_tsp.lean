-- Prove2me | Theorems.hex_68.hex_b5.Thm_MetricTSPSublinear_overview_examples_tsp
-- name    : MetricTSPSublinear.overview_examples_tsp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:20:57.819434+00:00
-- url     : https://prove2.me/theorems/68b5018d-352e-5978-b462-053527a92a25
-- title:
--   Overview examples: TSP of the path is $2(n-1)$, TSP of the cycle is $n$ (tight for $2K\le\mathrm{TSP}$)
-- statement:
--   The TSP values of the two worked examples in the overview of Azarmehr–Behnezhad (Section 2.1.2). The Cut-LP value $K$ is lower-bounded through inequality (2), $2K\le\mathrm{TSP}$. The examples are a path metric, where $\mathrm{TSP}$ is close to $2M$, and a cycle metric, where $\mathrm{TSP}$ is close to $M$.
--
--   **Setting.** Let $n\ge 3$ and identify the points with $\{0,1,\dots,n-1\}$.
--
--   1. The **path metric** is $d_P(i,j)=|i-j|$.
--   2. The **cycle metric** is $d_C(i,j)=\min(|i-j|,\,n-|i-j|)$, the shortest-path distance on the $n$-cycle with unit edges.
--
--   For a cost $c$, $\mathrm{TSP}(c)$ is the minimum over cyclic orders $\pi$ of the points of $\sum_i c(\pi_i,\pi_{i+1})$, indices taken modulo $n$.
--
--   **Claim.**
--   $$\mathrm{TSP}(d_P)=2(n-1),\qquad \mathrm{TSP}(d_C)=n .$$
--
--   For both metrics the lower bound is exactly $2K$: the Cut-LP values are $K(d_P)=n-1$ (`path_metric_cutLP`) and $K(d_C)=n/2$ (`cycle_metric_cutLP`). So inequality (2) is tight on these examples. Since $M(d_P)=M(d_C)=n-1$, the path has $\mathrm{TSP}=2M$, while the cycle has $\mathrm{TSP}=M+1$. This shows the TSP-to-MST ratio is not determined by $M$ alone.
--
--   **Formalization Note** `MetricTSP.tspOpt` is the infimum of `MetricTSP.tourCost c π` over permutations $\pi$ of `Fin n`, and the tour visits $\pi(0),\pi(1),\dots$ via `finRotate`. Points are the naturals $0,\dots,n-1$ cast to $\mathbb R$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.1.1 inequality (2) and Section 2.1.2 examples (pp.3-4)

import Mathlib
import Definitions.hex_fa.hex_29.Def_MetricTSP_model

namespace MetricTSPSublinear

theorem overview_examples_tsp (n : ℕ) (hn : 3 ≤ n) :
    MetricTSP.tspOpt (fun i j : Fin n => |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) = 2 * ((n : ℝ) - 1) ∧
    MetricTSP.tspOpt (fun i j : Fin n =>
      min |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ((n : ℝ) - |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|)) = (n : ℝ) := by sorry

end MetricTSPSublinear
