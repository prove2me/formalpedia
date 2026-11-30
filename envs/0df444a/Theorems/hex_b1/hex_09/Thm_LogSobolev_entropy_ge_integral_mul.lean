-- Prove2me | Theorems.hex_b1.hex_09.Thm_LogSobolev_entropy_ge_integral_mul
-- name    : LogSobolev.entropy_ge_integral_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:29:44.432176+00:00
-- url     : https://prove2.me/theorems/b1096291-1885-4528-8774-4b0c0e86b808
-- title:
--   Log Sobolev: entropy ge integral mul
-- statement:
--   The fundamental lower bound: Ent(Y) ≥ E[UY] for any real-valued U with E[e^U] = 1.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean#L305-L326
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean#L305-L326

import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem LogSobolev.entropy_ge_integral_mul [IsProbabilityMeasure μ]
    (U Y : Ω → ℝ) (hU_meas : Measurable U) (hY_meas : Measurable Y)
    (hU_exp_int : ∫ ω, exp (U ω) ∂μ = 1)
    (hU_exp_integrable : Integrable (fun ω => exp (U ω)) μ)
    (hY_nn : 0 ≤ᵐ[μ] Y)
    (hUY_int : Integrable (fun ω => U ω * Y ω) μ)
    (hY_log_int : Integrable (fun ω => Y ω * log (Y ω)) μ)
    (hg_int : Integrable (fun ω => Y ω * exp (-U ω)) (expMeasure μ U))
    (hglogg_int : Integrable (fun ω => (Y ω * exp (-U ω)) * log (Y ω * exp (-U ω)))
        (expMeasure μ U)) :
    ∫ ω, U ω * Y ω ∂μ ≤ entropy μ Y := by sorry
