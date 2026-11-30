-- Prove2me | Theorems.hex_89.hex_49.Thm_LeastSquares_linear_local_gaussian_complexity_bound_rank
-- name    : LeastSquares.linear_local_gaussian_complexity_bound_rank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:09:23.909265+00:00
-- url     : https://prove2.me/theorems/89499849-e5c0-521e-8daf-a22f71b39f95
-- title:
--   Least Squares: linear local gaussian complexity bound rank
-- statement:
--   Rank-based linear local Gaussian complexity bound.
--
--   The local Gaussian complexity of the linear predictor class at radius δ satisfies:
--     G_n(δ) ≤ (96 · √2) · δ · √r / √n
--
--   where r = designMatrixRank x is the rank of the design matrix.
--
--   This generalizes `linear_local_gaussian_complexity_bound` by replacing the full-rank
--   assumption `hinj` with the weaker assumption `0 < designMatrixRank x`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/GaussianComplexity.lean#L79-L108
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/GaussianComplexity.lean#L79-L108

import Definitions.hex_98.hex_4a.Def_SLT_LeastSquares_LinearRegression_EntropyIntegral
import Definitions.hex_73.hex_fa.Def_SLT_LeastSquares_LinearRegression_EmpiricalProcess
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.linear_local_gaussian_complexity_bound_rank (n d : ℕ) (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ)
    (hr : 0 < designMatrixRank x) :
    LocalGaussianComplexity n (linearPredictorClass d) δ x ≤
    (96 * Real.sqrt 2) * δ * Real.sqrt (designMatrixRank x) / Real.sqrt n := by sorry
