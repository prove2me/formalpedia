-- Prove2me | Theorems.hex_59.hex_bb.Thm_P2M_LeastSquares_linear_C__rank_pos_bee0493452b5
-- name    : P2M_LeastSquares_linear_C__rank_pos_bee0493452b5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:09:48.158812+00:00
-- url     : https://prove2.me/theorems/59bbe5a8-80a2-5fa9-b3fe-cecbd208cfe3
-- title:
--   P2 M Least Squares linear C  rank pos bee0493452b5: P2 M Least Squares linear C  rank pos bee0493452b5
-- statement:
--   The P2 M Least Squares linear C  rank pos bee0493452b5 construction uses the P2 M Least Squares linear C  rank pos bee0493452b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L573-L575
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L573-L575

import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_ee.hex_2e.Def_SLT_LeastSquares_LinearRegression_MinimaxRate
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n d : ℕ}

theorem P2M_LeastSquares_linear_C__rank_pos_bee0493452b5 : 0 < linear_C₁_rank := by sorry

alias «LeastSquares».«linear_C₁_rank_pos» := P2M_LeastSquares_linear_C__rank_pos_bee0493452b5
