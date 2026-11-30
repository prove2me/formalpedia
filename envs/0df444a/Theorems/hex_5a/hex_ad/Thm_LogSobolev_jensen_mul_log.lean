-- Prove2me | Theorems.hex_5a.hex_ad.Thm_LogSobolev_jensen_mul_log
-- name    : LogSobolev.jensen_mul_log
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:56:32.217505+00:00
-- url     : https://prove2.me/theorems/5aad5610-b402-5fba-8ac7-89b15a58dc60
-- title:
--   Log Sobolev: jensen mul log
-- statement:
--   Jensen's inequality for the convex function x * log(x).
--       For a probability measure μ and nonnegative integrable f,
--       (∫ f dμ) * log(∫ f dμ) ≤ ∫ f * log(f) dμ.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/Entropy.lean#L85-L110
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/Entropy.lean#L85-L110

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

theorem LogSobolev.jensen_mul_log [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf_nn : 0 ≤ᵐ[μ] f)
    (hf_int : Integrable f μ)
    (hf_log_int : Integrable (fun ω => f ω * log (f ω)) μ) :
    (∫ ω, f ω ∂μ) * log (∫ ω, f ω ∂μ) ≤ ∫ ω, f ω * log (f ω) ∂μ := by sorry
