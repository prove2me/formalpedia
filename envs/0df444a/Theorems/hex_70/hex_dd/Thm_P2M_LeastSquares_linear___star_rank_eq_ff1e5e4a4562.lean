-- Prove2me | Theorems.hex_70.hex_dd.Thm_P2M_LeastSquares_linear___star_rank_eq_ff1e5e4a4562
-- name    : P2M_LeastSquares_linear___star_rank_eq_ff1e5e4a4562
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:09:39.69249+00:00
-- url     : https://prove2.me/theorems/70dd0676-1c5e-5f3c-9ea5-ac54205d9167
-- title:
--   P2 M Least Squares linear   star rank eq ff1e5e4a4562: P2 M Least Squares linear   star rank eq ff1e5e4a4562
-- statement:
--   The P2 M Least Squares linear   star rank eq ff1e5e4a4562 construction uses the P2 M Least Squares linear   star rank eq ff1e5e4a4562 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L461-L464
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L461-L464

import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_ee.hex_2e.Def_SLT_LeastSquares_LinearRegression_MinimaxRate
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n d : ℕ}

theorem P2M_LeastSquares_linear___star_rank_eq_ff1e5e4a4562 (σ : ℝ) (r n : ℕ) :
    linear_δ_star_rank σ r n = 192 * Real.sqrt 2 * σ * Real.sqrt r / Real.sqrt n := by sorry

alias «LeastSquares».«linear_δ_star_rank_eq» := P2M_LeastSquares_linear___star_rank_eq_ff1e5e4a4562
