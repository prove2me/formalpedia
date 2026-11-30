-- Prove2me | Theorems.hex_86.hex_f5.Thm_P2M_LeastSquares_linear_C__rank_pos_7ace72593b62
-- name    : P2M_LeastSquares_linear_C__rank_pos_7ace72593b62
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:09:49.709789+00:00
-- url     : https://prove2.me/theorems/86f543f2-63c1-56bb-abb2-ec3bef280ff6
-- title:
--   P2 M Least Squares linear C  rank pos 7ace72593b62: P2 M Least Squares linear C  rank pos 7ace72593b62
-- statement:
--   The P2 M Least Squares linear C  rank pos 7ace72593b62 construction uses the P2 M Least Squares linear C  rank pos 7ace72593b62 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L580-L582
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L580-L582

import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_ee.hex_2e.Def_SLT_LeastSquares_LinearRegression_MinimaxRate
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n d : ℕ}

theorem P2M_LeastSquares_linear_C__rank_pos_7ace72593b62 : 0 < linear_C₂_rank := by sorry

alias «LeastSquares».«linear_C₂_rank_pos» := P2M_LeastSquares_linear_C__rank_pos_7ace72593b62
