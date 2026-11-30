-- Prove2me | Theorems.hex_8e.hex_48.Thm_LogSobolev_expMeasureEReal_isProbabilityMeasure
-- name    : LogSobolev.expMeasureEReal_isProbabilityMeasure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:01:12.519934+00:00
-- url     : https://prove2.me/theorems/8e485008-5732-547c-b74a-1cc64917f089
-- title:
--   Log Sobolev: exp Measure EReal is Probability Measure
-- statement:
--   When expIntegralEReal μ U = 1, the tilted measure is a probability measure.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean#L440-L446
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean#L440-L446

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

theorem LogSobolev.expMeasureEReal_isProbabilityMeasure [IsProbabilityMeasure μ]
    (U : Ω → EReal) (_hU_meas : Measurable U)
    (hU_int : expIntegralEReal μ U = 1) :
    IsProbabilityMeasure (expMeasureEReal μ U) := by sorry
