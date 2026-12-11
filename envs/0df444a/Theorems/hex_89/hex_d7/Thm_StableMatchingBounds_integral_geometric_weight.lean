-- Prove2me | Theorems.hex_89.hex_d7.Thm_StableMatchingBounds_integral_geometric_weight
-- name    : StableMatchingBounds.integral_geometric_weight
-- status  : Proved
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:28:22.992175+00:00
-- url     : https://prove2.me/theorems/89d7f8f7-11d2-5786-8c74-e27c7f63a203
-- title:
--   Exact integral of the geometric weight
-- statement:
--   For any natural $k$, the Lebesgue integral of the geometric weight is
--
--   $$
--   \int_0^1 x^2(1-x)^k\,dx=\frac{2}{(k+1)(k+2)(k+3)}.
--   $$
--
--   The endpoint convention has no effect on this integral.
-- source:
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/GeometricBenchmark/Independent.lean#L188-L219
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.
--   Paper: Ken-ichi Kawarabayashi, Hikaru Wada, and Masataka Yoneda, A Sub-3ⁿ Upper Bound on the Number of Stable Matchings, arXiv:2611.06604v1. Lemma 3.10 (integral evaluation in the proof), PDF page 19, https://arxiv.org/pdf/2611.06604v1#page=19

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Notation
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent

open MeasureTheory ProbabilityTheory

open scoped ENNReal

open StableMatchingBounds

theorem StableMatchingBounds.integral_geometric_weight (k : ℕ) :
    (∫ x in Set.Icc (0 : ℝ) 1, x ^ 2 * (1 - x) ^ k) =
      2 / ((k + 1 : ℝ) * (k + 2 : ℝ) * (k + 3 : ℝ)) := by sorry
