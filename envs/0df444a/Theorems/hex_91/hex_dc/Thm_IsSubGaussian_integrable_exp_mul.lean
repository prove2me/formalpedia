-- Prove2me | Theorems.hex_91.hex_dc.Thm_IsSubGaussian_integrable_exp_mul
-- name    : IsSubGaussian.integrable_exp_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:49:42.172643+00:00
-- url     : https://prove2.me/theorems/91dc03ba-64e1-5e93-ab58-0153a1166836
-- title:
--   Is Sub Gaussian: integrable exp mul
-- statement:
--   A sub-Gaussian random variable has integrable exponential tilts.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L304-L309
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L304-L309

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Order.OrderClosed
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped ENNReal BigOperators NNReal Topology
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {A : Type v} [PseudoMetricSpace A]

theorem IsSubGaussian.integrable_exp_mul {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {σ_sq : ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (h_sg : IsSubGaussian X σ_sq μ) (t : ℝ) :
    Integrable (fun x => Real.exp (t * X x)) μ := by sorry
