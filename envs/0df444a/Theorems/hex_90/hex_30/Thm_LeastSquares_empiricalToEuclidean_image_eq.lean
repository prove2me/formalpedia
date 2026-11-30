-- Prove2me | Theorems.hex_90.hex_30.Thm_LeastSquares_empiricalToEuclidean_image_eq
-- name    : LeastSquares.empiricalToEuclidean_image_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:57:24.044119+00:00
-- url     : https://prove2.me/theorems/9030b25d-daaa-5bf1-af73-99352f623d61
-- title:
--   Least Squares: empirical To Euclidean image eq
-- statement:
--   The empirical image maps to the Euclidean localized ball under the scaling.
--       More precisely: empiricalToEuclidean '' linearLocalizedBallImage = euclideanLocalizedBall
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L140-L169
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L140-L169

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.empiricalToEuclidean_image_eq (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    empiricalToEuclidean n '' linearLocalizedBallImage n d δ x =
    euclideanLocalizedBall n d δ x := by sorry
