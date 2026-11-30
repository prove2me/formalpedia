-- Prove2me | Theorems.hex_d8.hex_3d.Thm_IsSubGaussian_integrable
-- name    : IsSubGaussian.integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:49:42.089258+00:00
-- url     : https://prove2.me/theorems/d83dce64-6ede-5789-b9cd-c3bb5130db7c
-- title:
--   Is Sub Gaussian: integrable
-- statement:
--   A sub-Gaussian real random variable is integrable.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L319-L337
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L319-L337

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

theorem IsSubGaussian.integrable {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {σ_sq : ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (h_sg : IsSubGaussian X σ_sq μ) :
    Integrable X μ := by sorry
