-- Prove2me | Theorems.hex_cd.hex_ac.Thm_LogSobolev_deriv_deriv_gMinus
-- name    : LogSobolev.deriv_deriv_gMinus
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:12:26.842702+00:00
-- url     : https://prove2.me/theorems/cdac59e3-951c-5199-b109-8976f12df1ce
-- title:
--   Log Sobolev: deriv deriv g Minus
-- statement:
--   The Log Sobolev construction uses the deriv deriv g Minus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/TwoPoint.lean#L186-L208
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/TwoPoint.lean#L186-L208

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Definitions.hex_b1.hex_ea.Def_SLT_GaussianLSI_TwoPoint
set_option autoImplicit false
open Real Set Filter
open scoped BigOperators Topology
noncomputable section
open LogSobolev

theorem LogSobolev.deriv_deriv_gMinus {t : ℝ} (ht : t < 1) : deriv (deriv gMinus) t = 1 / (1 - t) := by sorry
