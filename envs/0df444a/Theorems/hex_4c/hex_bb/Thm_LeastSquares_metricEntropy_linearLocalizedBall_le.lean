-- Prove2me | Theorems.hex_4c.hex_bb.Thm_LeastSquares_metricEntropy_linearLocalizedBall_le
-- name    : LeastSquares.metricEntropy_linearLocalizedBall_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:04:51.433645+00:00
-- url     : https://prove2.me/theorems/4cbb6338-dde4-554c-8c46-1da7aaa0af74
-- title:
--   Least Squares: metric Entropy linear Localized Ball le
-- statement:
--   The metric entropy of the linear localized ball is bounded by d * log(1 + 2δ/ε).
--       This follows from the covering number bound N(ε, s) ≤ (1 + 2δ/ε)^d.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EntropyIntegral.lean#L117-L184
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EntropyIntegral.lean#L117-L184

import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_98.hex_4a.Def_SLT_LeastSquares_LinearRegression_EntropyIntegral
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.metricEntropy_linearLocalizedBall_le (hn : 0 < n) (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hinj : Function.Injective (designMatrixMul x)) :
    metricEntropy ε (linearLocalizedBallImage n d δ x) ≤ d * Real.log (1 + 2 * δ / ε) := by sorry
