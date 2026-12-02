-- Prove2me | Theorems.hex_9e.hex_b8.Thm_BackreferenceMatching_theorem_4
-- name    : BackreferenceMatching.theorem_4
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-01T16:14:54.642718+00:00
-- url     : https://prove2.me/theorems/9eb85e3e-90e0-5a18-acda-5cb16172dc36
-- title:
--   Theorem 4. A fixed two-use expression with a superlinear lower bound
-- statement:
--   Assume the no-almost-linear-time triangle-detection hypothesis. Some fixed expression with at most two variables and at most two reads on every computation has a constant $\delta>0$ such that, for every $\varepsilon>0$, its matching problem has no $O(n^{1+\delta-\varepsilon})$-time algorithm. Here $n$ is the length of the input word. The formulation uses always-correct randomized word RAMs and expected instruction counts.
-- source:
--   Soh Kumabe and Yuya Uezato, On the Complexity of the Matching Problem of Regular Expressions with Backreferences, arXiv:2605.07289, Theorem 4 (§3.2). https://arxiv.org/html/2605.07289v1#Thmtheorem4

import Definitions.hex_12.hex_a5.Def_BackreferenceMatching_ExpectedTime

namespace BackreferenceMatching

theorem theorem_4 (h : TriangleHypothesis) :
    ∃ (q : ℕ) (e : Expr q) (δ : ℝ), e.variableCount ≤ 2 ∧ BoundedUse 2 e ∧
      0 < δ ∧ ∀ ε : ℝ, 0 < ε → ¬ ExpectedFixedAlgorithm e (1 + δ - ε) := by
  sorry

end BackreferenceMatching
