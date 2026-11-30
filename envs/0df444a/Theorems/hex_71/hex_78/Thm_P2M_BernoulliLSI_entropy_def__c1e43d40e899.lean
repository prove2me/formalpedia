-- Prove2me | Theorems.hex_71.hex_78.Thm_P2M_BernoulliLSI_entropy_def__c1e43d40e899
-- name    : P2M_BernoulliLSI_entropy_def__c1e43d40e899
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:24:48.598828+00:00
-- url     : https://prove2.me/theorems/717866cf-5f9e-5e3c-9fb2-f33957c2a3e3
-- title:
--   P2 M Bernoulli LSI entropy def  c1e43d40e899: P2 M Bernoulli LSI entropy def  c1e43d40e899
-- statement:
--   Entropy equals ∫ f log f - (∫ f) log(∫ f) by definition
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L397-L398
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L397-L398

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Logic.Function.Basic
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_b1.hex_ea.Def_SLT_GaussianLSI_TwoPoint
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Definitions.hex_4c.hex_ff.Def_SLT_GaussianLSI_BernoulliLSI
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
open BernoulliLSI
variable {n : ℕ}

theorem P2M_BernoulliLSI_entropy_def__c1e43d40e899 {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) :
    LogSobolev.entropy μ f = ∫ ω, f ω * log (f ω) ∂μ - (∫ ω, f ω ∂μ) * log (∫ ω, f ω ∂μ) := by sorry

alias «BernoulliLSI».«entropy_def'» := P2M_BernoulliLSI_entropy_def__c1e43d40e899
