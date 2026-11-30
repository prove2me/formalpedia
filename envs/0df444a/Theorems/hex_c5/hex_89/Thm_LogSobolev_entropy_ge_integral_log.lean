-- Prove2me | Theorems.hex_c5.hex_89.Thm_LogSobolev_entropy_ge_integral_log
-- name    : LogSobolev.entropy_ge_integral_log
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:02:59.042808+00:00
-- url     : https://prove2.me/theorems/c58956a6-3d07-5235-9d2c-899a2c59b43e
-- title:
--   Log Sobolev: entropy ge integral log
-- statement:
--   **Entropy Upper Bound (Corollary of T-Parameterized Duality)**
--
--       For **any** nonnegative integrable random variable T with E[T] > 0:
--
--         Ent(Y) ≥ E[Y(log T - log E[T])]
--
--       where the right-hand side is in EReal (extended reals).
--
--       This is an immediate consequence of `entropy_duality_T`: since entropy equals
--       the supremum over all such T, it must be at least any particular value.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualEntApp.lean#L423-L434
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualEntApp.lean#L423-L434

import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Classical
open scoped ENNReal NNReal EReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem LogSobolev.entropy_ge_integral_log [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_meas : Measurable Y)
    (hY_nn : 0 ≤ᵐ[μ] Y)
    (hY_int : Integrable Y μ)
    (hY_log_int : Integrable (fun ω => Y ω * Real.log (Y ω)) μ)
    (T : Ω → ℝ) (hT_meas : Measurable T)
    (hT_nn : 0 ≤ᵐ[μ] T)
    (hT_int : Integrable T μ)
    (hT_mean_pos : 0 < ∫ ω, T ω ∂μ) :
    integralYLogT μ Y T ≤ (entropy μ Y : EReal) := by sorry
