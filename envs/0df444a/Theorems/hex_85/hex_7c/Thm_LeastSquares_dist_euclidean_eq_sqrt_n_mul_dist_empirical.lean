-- Prove2me | Theorems.hex_85.hex_7c.Thm_LeastSquares_dist_euclidean_eq_sqrt_n_mul_dist_empirical
-- name    : LeastSquares.dist_euclidean_eq_sqrt_n_mul_dist_empirical
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:55:12.295463+00:00
-- url     : https://prove2.me/theorems/857cfe58-65b4-58b9-b2ee-d72ada02802e
-- title:
--   Least Squares: dist euclidean eq sqrt n mul dist empirical
-- statement:
--   Distance in EuclideanSpace equals √n times distance in EmpiricalSpace
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L70-L95
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L70-L95

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.dist_euclidean_eq_sqrt_n_mul_dist_empirical (hn : 0 < n)
    (v₁ v₂ : EmpiricalSpace n) :
    dist (empiricalToEuclidean n v₁) (empiricalToEuclidean n v₂) =
    Real.sqrt n * dist v₁ v₂ := by sorry
