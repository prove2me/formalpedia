-- Prove2me | Theorems.hex_b9.hex_7b.Thm_LeastSquares_designMatrixRange_finrank_eq_of_injective
-- name    : LeastSquares.designMatrixRange_finrank_eq_of_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:55:26.959051+00:00
-- url     : https://prove2.me/theorems/b97b628a-f21a-5320-9d68-2043771760d8
-- title:
--   Least Squares: design Matrix Range finrank eq of injective
-- statement:
--   When the design matrix has full column rank, the range is d-dimensional
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L297-L304
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L297-L304

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.designMatrixRange_finrank_eq_of_injective
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hinj : Function.Injective (designMatrixMul x)) :
    Module.finrank ℝ (designMatrixRangeSubmodule x) = d := by sorry
