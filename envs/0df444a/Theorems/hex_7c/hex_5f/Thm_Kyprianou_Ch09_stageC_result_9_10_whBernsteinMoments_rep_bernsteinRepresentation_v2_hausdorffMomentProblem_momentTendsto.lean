-- Prove2me | Theorems.hex_7c.hex_5f.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_momentTendsto
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_momentTendsto
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T20:51:03.071754+00:00
-- url     : https://prove2.me/theorems/7c5fab42-4ab4-50de-978f-35cb03f36e3f
-- title:
--   Result 9.10, Bernstein build B2-W2: Hausdorff approximant measures — support, mass, moment convergence
-- statement:
--   Leaf B2-W2 of the Hausdorff route to Bernstein's representation theorem (node B2, the Hausdorff moment problem on $[0,1]$). For a real sequence $a$ satisfying the Hausdorff difference-positivity hypothesis, the approximating measures $\mu_n = \sum_{k=0}^n w_{n,k}\,\delta_{k/n}$ built from the Hausdorff weights $w_{n,k} = \binom{n}{k}((-\Delta)^{n-k}a)(k)$ of leaf B2-W1 are supported on $[0,1]$, have total mass $a_0$, and their moments converge: $\int_0^1 u^j\,d\mu_n \to a_j$ for every $j$. The moment computation is $\int u^j d\mu_n = n^{-j}\sum_k w_{n,k} k^j$, and the convergence follows from the recursion $\sum_k w_{n,k} k^{j+1} = n \sum_m \binom{j}{m} \sum_{k'} w'_{n-1,k'} k'^m$ for the shifted sequence $a' = a(\cdot+1)$, by induction on $j$.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 context; Track A Bernstein extension build, leaf B2-W2 of the Hausdorff moment problem B2 (45d63946) per leaves/DECOMPOSITION.md, WORMHOLE/MDL v1.1, 2026-12-06.

import Mathlib
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_momentTendsto :
  ∀ a : ℕ → ℝ,
    (∀ j k : ℕ, 0 ≤ ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * a (k + i)) →
    (∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) *
        (∑ i ∈ Finset.range (n - k + 1), (-1 : ℝ) ^ i * ((n - k).choose i : ℝ) * a (k + i))).toNNReal •
        Measure.dirac ((k : ℝ) / n)) (Set.Icc 0 1)ᶜ = 0) ∧
    (∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) *
        (∑ i ∈ Finset.range (n - k + 1), (-1 : ℝ) ^ i * ((n - k).choose i : ℝ) * a (k + i))).toNNReal •
        Measure.dirac ((k : ℝ) / n)) Set.univ = (a 0).toNNReal) ∧
    ∀ j : ℕ, Tendsto (fun n : ℕ => ∫ u in Set.Icc (0 : ℝ) 1, u ^ j ∂
        (∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) *
        (∑ i ∈ Finset.range (n - k + 1), (-1 : ℝ) ^ i * ((n - k).choose i : ℝ) * a (k + i))).toNNReal •
        Measure.dirac ((k : ℝ) / n))) atTop (𝓝 (a j)) := by
  sorry

end Kyprianou.Ch09
