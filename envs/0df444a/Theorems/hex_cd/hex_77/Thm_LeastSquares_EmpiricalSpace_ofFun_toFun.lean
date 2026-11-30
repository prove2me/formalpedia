-- Prove2me | Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
-- name    : LeastSquares.EmpiricalSpace.ofFun_toFun
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:28:48.05235+00:00
-- url     : https://prove2.me/theorems/cd7714f0-9fcf-5532-8392-4ea9ca7ccf70
-- title:
--   Empirical Space: of Fun to Fun
-- statement:
--   The Empirical Space construction uses the of Fun to Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Defs.lean#L185-L185
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Defs.lean#L185-L185

import Mathlib
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}
open LeastSquares.EmpiricalSpace

theorem LeastSquares.EmpiricalSpace.ofFun_toFun (n : ℕ) (v : EmpiricalSpace n) : ofFun n (toFun n v) = v := by sorry

attribute [defeq] LeastSquares.EmpiricalSpace.ofFun_toFun
