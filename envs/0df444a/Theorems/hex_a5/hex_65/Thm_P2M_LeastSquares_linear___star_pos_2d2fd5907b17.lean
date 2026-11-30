-- Prove2me | Theorems.hex_a5.hex_65.Thm_P2M_LeastSquares_linear___star_pos_2d2fd5907b17
-- name    : P2M_LeastSquares_linear___star_pos_2d2fd5907b17
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:09:09.235566+00:00
-- url     : https://prove2.me/theorems/a5654a24-f0e6-5257-878a-f2116ab12502
-- title:
--   P2 M Least Squares linear   star pos 2d2fd5907b17: P2 M Least Squares linear   star pos 2d2fd5907b17
-- statement:
--   The critical radius is positive when σ > 0, d > 0, n > 0
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L71-L74
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L71-L74

import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_ee.hex_2e.Def_SLT_LeastSquares_LinearRegression_MinimaxRate
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n d : ℕ}

theorem P2M_LeastSquares_linear___star_pos_2d2fd5907b17 {σ : ℝ} (hσ : 0 < σ) (hd : 0 < d) (hn : 0 < n) :
    0 < linear_δ_star σ d n := by sorry

alias «LeastSquares».«linear_δ_star_pos» := P2M_LeastSquares_linear___star_pos_2d2fd5907b17
