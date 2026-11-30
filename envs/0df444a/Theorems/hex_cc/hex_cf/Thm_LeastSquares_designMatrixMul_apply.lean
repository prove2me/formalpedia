-- Prove2me | Theorems.hex_cc.hex_cf.Thm_LeastSquares_designMatrixMul_apply
-- name    : LeastSquares.designMatrixMul_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:47:38.288374+00:00
-- url     : https://prove2.me/theorems/cccf0a4d-210a-5a06-98de-9982b7f0897b
-- title:
--   Least Squares: design Matrix Mul apply
-- statement:
--   The design matrix applied to θ gives inner products at each sample point
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/DesignMatrix.lean#L48-L50
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/DesignMatrix.lean#L48-L50

import Definitions.hex_0d.hex_75.Def_SLT_LeastSquares_LinearRegression_LinearPredictorClass
import Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.designMatrixMul_apply (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (designMatrixMul x θ) i = @inner ℝ _ _ θ (x i) := by sorry
