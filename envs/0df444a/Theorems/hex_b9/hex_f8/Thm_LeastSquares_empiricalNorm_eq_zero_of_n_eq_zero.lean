-- Prove2me | Theorems.hex_b9.hex_f8.Thm_LeastSquares_empiricalNorm_eq_zero_of_n_eq_zero
-- name    : LeastSquares.empiricalNorm_eq_zero_of_n_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:18:22.805273+00:00
-- url     : https://prove2.me/theorems/b9f87ef9-5e1e-5f5e-845e-f1309f9f629a
-- title:
--   Least Squares: empirical Norm eq zero of n eq zero
-- statement:
--   The empirical norm is zero when n = 0
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1DesignMatrix.lean#L152-L155
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1DesignMatrix.lean#L152-L155

import Definitions.hex_81.hex_90.Def_SLT_LeastSquares_L1Regression_L1ShiftedClass
import Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.empiricalNorm_eq_zero_of_n_eq_zero (f : Fin 0 → ℝ) :
    empiricalNorm 0 f = 0 := by sorry
