-- Prove2me | Theorems.hex_9e.hex_47.Thm_LeastSquares_diam_linearLocalizedBallImage_le
-- name    : LeastSquares.diam_linearLocalizedBallImage_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:20:44.426886+00:00
-- url     : https://prove2.me/theorems/9e47fe3e-d416-5c87-a0b4-7f3a13ed3625
-- title:
--   Least Squares: diam linear Localized Ball Image le
-- statement:
--   Diameter bound: the diameter of the localized ball image is at most 2δ
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/LocalizedBall.lean#L168-L213
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/LocalizedBall.lean#L168-L213

import Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.diam_linearLocalizedBallImage_le (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 ≤ δ) :
    Metric.diam (linearLocalizedBallImage n d δ x) ≤ 2 * δ := by sorry
