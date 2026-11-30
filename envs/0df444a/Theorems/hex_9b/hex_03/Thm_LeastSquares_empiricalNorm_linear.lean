-- Prove2me | Theorems.hex_9b.hex_03.Thm_LeastSquares_empiricalNorm_linear
-- name    : LeastSquares.empiricalNorm_linear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:47:36.188783+00:00
-- url     : https://prove2.me/theorems/9b034b37-a4b2-53ad-877c-40dfdae49929
-- title:
--   Least Squares: empirical Norm linear
-- statement:
--   The empirical norm of a linear predictor in terms of the design matrix
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/DesignMatrix.lean#L89-L97
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/DesignMatrix.lean#L89-L97

import Definitions.hex_0d.hex_75.Def_SLT_LeastSquares_LinearRegression_LinearPredictorClass
import Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.empiricalNorm_linear (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    empiricalNorm n (fun i => @inner ℝ _ _ θ (x i)) =
    (n : ℝ)⁻¹.sqrt * ‖designMatrixMul x θ‖ := by sorry
