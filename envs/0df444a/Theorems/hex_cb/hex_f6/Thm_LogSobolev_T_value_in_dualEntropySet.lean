-- Prove2me | Theorems.hex_cb.hex_f6.Thm_LogSobolev_T_value_in_dualEntropySet
-- name    : LogSobolev.T_value_in_dualEntropySet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:02:48.513951+00:00
-- url     : https://prove2.me/theorems/cbf61e41-3f86-4474-86dd-969fa93336f0
-- title:
--   Log Sobolev: T value in dual Entropy Set
-- statement:
--   For T with proper positivity, the value is in dualEntropySet.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualEntApp.lean#L154-L228
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualEntApp.lean#L154-L228

import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Classical
open scoped ENNReal NNReal EReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem LogSobolev.T_value_in_dualEntropySet [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_nn : 0 ≤ᵐ[μ] Y)
    (T : Ω → ℝ) (hT_meas : Measurable T) (hT_nn : 0 ≤ᵐ[μ] T)
    (hT_int : Integrable T μ) (hT_mean_pos : 0 < ∫ ω, T ω ∂μ)
    (hT_pos_on_Y : ∀ᵐ ω ∂μ, 0 < Y ω → 0 < T ω)
    (hYlogT_int : Integrable (fun ω => Y ω * (Real.log (T ω) - Real.log (∫ ω', T ω' ∂μ))) μ) :
    ∫ ω, Y ω * (Real.log (T ω) - Real.log (∫ ω', T ω' ∂μ)) ∂μ ∈ dualEntropySet μ Y := by sorry
