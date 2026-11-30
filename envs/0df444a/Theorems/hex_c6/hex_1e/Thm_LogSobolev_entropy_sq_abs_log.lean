-- Prove2me | Theorems.hex_c6.hex_1e.Thm_LogSobolev_entropy_sq_abs_log
-- name    : LogSobolev.entropy_sq_abs_log
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:12:12.927826+00:00
-- url     : https://prove2.me/theorems/c61e9cd7-791c-5423-87ae-622a33885f6c
-- title:
--   Log Sobolev: entropy sq abs log
-- statement:
--   Entropy of f² in terms of 2 * f² * log|f|.
--       This is sometimes a more convenient form.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/Entropy.lean#L152-L161
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/Entropy.lean#L152-L161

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

theorem LogSobolev.entropy_sq_abs_log [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf_norm : ∫ ω, (f ω)^2 ∂μ = 1)
    (hf_pos : ∀ᵐ ω ∂μ, f ω ≠ 0) :
    entropy μ (f · ^2) = 2 * ∫ ω, (f ω)^2 * log |f ω| ∂μ := by sorry
