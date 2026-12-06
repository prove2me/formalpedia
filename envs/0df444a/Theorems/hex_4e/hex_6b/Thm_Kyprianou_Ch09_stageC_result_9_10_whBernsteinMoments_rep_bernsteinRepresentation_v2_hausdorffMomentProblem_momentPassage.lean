-- Prove2me | Theorems.hex_4e.hex_6b.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_momentPassage
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_momentPassage
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T22:19:16.158229+00:00
-- url     : https://prove2.me/theorems/4e6b9e24-f8f2-54d3-a0a5-0e55b3acee5e
-- title:
--   Result 9.10, Bernstein build B2-M: moment passage through a cluster point of finite measures
-- statement:
--   Leaf B2-M of the Hausdorff route to Bernstein's representation theorem (node B2, the Hausdorff moment problem on $[0,1]$). If $\gamma$ is a cluster point (in the weak topology of finite measures) of a sequence $\mu_n$ of finite measures all supported on $[0,1]$, with $\gamma$ itself supported on $[0,1]$, and if the $j$-th moments of $\mu_n$ over $[0,1]$ converge to $a_j$ for every $j$, then the moments of $\gamma$ are exactly the $a_j$: $\int_0^1 u^j\,d\gamma = a_j$. Proof idea: on measures supported on $[0,1]$ the moment functional agrees with the integral of the bounded continuous clamped power $u \mapsto (\max 0 (\min u 1))^j$, which is continuous in the FiniteMeasure topology (Mathlib's `FiniteMeasure.continuous_integral_boundedContinuousFunction`, donors 7/6 of GAMMAH.md transported from ProbabilityMeasure to FiniteMeasure); a cluster point frequently visits every neighbourhood of $\gamma$, while the moments converge, so the $\gamma$-moment and $a_j$ are within every $\varepsilon$. Statement note: DECOMPOSITION.md prints the hypothesis as `ClusterPt γ atTop μ`; the elaborable form filed here is `MapClusterPt γ atTop μ`, which is *defined* as `ClusterPt γ (Filter.map μ atTop)` — the same proposition (the same rendering B2-X was filed with).
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 context; Track A Bernstein extension build, leaf B2-M of the Hausdorff moment problem B2 (45d63946) per leaves/DECOMPOSITION.md, WORMHOLE/MDL v1.1, 2026-12-06.

import Mathlib
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_momentPassage :
  ∀ (μ : ℕ → FiniteMeasure ℝ) (γ : FiniteMeasure ℝ) (a : ℕ → ℝ),
    MapClusterPt γ atTop μ →
    (∀ n : ℕ, (μ n : Measure ℝ) (Set.Icc 0 1)ᶜ = 0) →
    (γ : Measure ℝ) (Set.Icc 0 1)ᶜ = 0 →
    (∀ j : ℕ, Tendsto (fun n : ℕ => ∫ u in Set.Icc (0 : ℝ) 1, u ^ j ∂(μ n : Measure ℝ)) atTop (𝓝 (a j))) →
    ∀ j : ℕ, ∫ u in Set.Icc (0 : ℝ) 1, u ^ j ∂(γ : Measure ℝ) = a j := by
  sorry

end Kyprianou.Ch09
