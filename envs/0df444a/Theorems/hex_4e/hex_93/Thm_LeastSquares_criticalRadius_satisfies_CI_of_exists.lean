-- Prove2me | Theorems.hex_4e.hex_93.Thm_LeastSquares_criticalRadius_satisfies_CI_of_exists
-- name    : LeastSquares.criticalRadius_satisfies_CI_of_exists
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:16:54.780157+00:00
-- url     : https://prove2.me/theorems/4e93816f-7015-54f9-a3ab-0aaf75ccf3ea
-- title:
--   Least Squares: critical Radius satisfies CI of exists
-- statement:
--   The Least Squares construction uses the critical Radius satisfies CI of exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/CriticalRadius.lean#L86-L89
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/CriticalRadius.lean#L86-L89

import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.criticalRadius_satisfies_CI_of_exists {n : ℕ} {σ : ℝ} {H : Set (X → ℝ)} {x : Fin n → X}
    (h : CriticalRadiusExists n σ H x) :
    satisfiesCriticalInequality n σ (criticalRadius n σ H x) H x := by sorry
