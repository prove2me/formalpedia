-- Prove2me | Theorems.hex_c0.hex_8a.Thm_LeastSquares_dudleyIntegrand_linearLocalizedBall_le
-- name    : LeastSquares.dudleyIntegrand_linearLocalizedBall_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:03:40.283947+00:00
-- url     : https://prove2.me/theorems/c08a2826-9ba5-5aed-a8fa-b72e8afa4281
-- title:
--   Least Squares: dudley Integrand linear Localized Ball le
-- statement:
--   The dudleyIntegrand for linear regression is bounded by the explicit entropy bound.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EntropyIntegral.lean#L196-L203
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EntropyIntegral.lean#L196-L203

import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_98.hex_4a.Def_SLT_LeastSquares_LinearRegression_EntropyIntegral
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.dudleyIntegrand_linearLocalizedBall_le (hn : 0 < n) (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hinj : Function.Injective (designMatrixMul x)) :
    dudleyIntegrand ε (linearLocalizedBallImage n d δ x) ≤
    ENNReal.ofReal (Real.sqrt (d * Real.log (1 + 2 * δ / ε))) := by sorry
