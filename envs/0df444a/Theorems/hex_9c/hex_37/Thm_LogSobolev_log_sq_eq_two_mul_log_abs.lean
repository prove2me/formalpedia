-- Prove2me | Theorems.hex_9c.hex_37.Thm_LogSobolev_log_sq_eq_two_mul_log_abs
-- name    : LogSobolev.log_sq_eq_two_mul_log_abs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:56:36.148869+00:00
-- url     : https://prove2.me/theorems/9c37c93f-99c8-516d-a18c-1a44b9e12b9d
-- title:
--   Log Sobolev: log sq eq two mul log abs
-- statement:
--   log(x^2) = 2 * log|x| for nonzero x.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/Entropy.lean#L145-L148
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/Entropy.lean#L145-L148

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem LogSobolev.log_sq_eq_two_mul_log_abs {x : ℝ} (hx : x ≠ 0) : log (x^2) = 2 * log |x| := by sorry
