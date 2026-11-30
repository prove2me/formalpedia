-- Prove2me | Theorems.hex_9b.hex_84.Thm_P2M_IsSubGaussianProcess_iff_IsSubGaussianProcess__1eb0955dae81
-- name    : P2M_IsSubGaussianProcess_iff_IsSubGaussianProcess__1eb0955dae81
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:06:35.653761+00:00
-- url     : https://prove2.me/theorems/9b84a105-f299-533a-939e-5677dba14506
-- title:
--   P2 M Is Sub Gaussian Process iff Is Sub Gaussian Process  1eb0955dae81: P2 M Is Sub Gaussian Process iff Is Sub Gaussian Process  1eb0955dae81
-- statement:
--   The P2 M Is Sub Gaussian Process iff Is Sub Gaussian Process  1eb0955dae81 construction uses the P2 M Is Sub Gaussian Process iff Is Sub Gaussian Process  1eb0955dae81 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L409-L411
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L409-L411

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

theorem P2M_IsSubGaussianProcess_iff_IsSubGaussianProcess__1eb0955dae81 {μ : Measure Ω} {X : A → Ω → ℝ} {σ : ℝ} :
    IsSubGaussianProcess μ X σ ↔ IsSubGaussianProcess' μ X σ := by sorry

alias «IsSubGaussianProcess_iff_IsSubGaussianProcess'» := P2M_IsSubGaussianProcess_iff_IsSubGaussianProcess__1eb0955dae81
