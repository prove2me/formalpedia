-- Prove2me | Theorems.hex_c0.hex_db.Thm_LeastSquares_norm_euclidean_eq_sqrt_n_mul_empiricalNorm
-- name    : LeastSquares.norm_euclidean_eq_sqrt_n_mul_empiricalNorm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:24:31.380147+00:00
-- url     : https://prove2.me/theorems/c0db338d-7994-5ae9-aa1f-057fbd1aee9c
-- title:
--   Least Squares: norm euclidean eq sqrt n mul empirical Norm
-- statement:
--   Norm in EuclideanSpace equals √n times empirical norm
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L98-L109
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L98-L109

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.norm_euclidean_eq_sqrt_n_mul_empiricalNorm (hn : 0 < n) (v : EmpiricalSpace n) :
    ‖empiricalToEuclidean n v‖ = Real.sqrt n * empiricalNorm n v := by sorry
