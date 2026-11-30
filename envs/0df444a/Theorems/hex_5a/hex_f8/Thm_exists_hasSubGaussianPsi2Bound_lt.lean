-- Prove2me | Theorems.hex_5a.hex_f8.Thm_exists_hasSubGaussianPsi2Bound_lt
-- name    : exists_hasSubGaussianPsi2Bound_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:51:02.294902+00:00
-- url     : https://prove2.me/theorems/5af8789f-a358-5248-8799-650305df003b
-- title:
--   exists has Sub Gaussian Psi2 Bound lt: exists has Sub Gaussian Psi2 Bound lt
-- statement:
--   The exists has Sub Gaussian Psi2 Bound lt construction uses the exists has Sub Gaussian Psi2 Bound lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L99-L109
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L99-L109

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

theorem exists_hasSubGaussianPsi2Bound_lt {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} {R : ℝ}
    (hfin : HasFiniteSubGaussianPsi2Norm X μ)
    (hR : subGaussianPsi2Norm X μ < R) :
    ∃ K : ℝ, HasSubGaussianPsi2Bound X μ K ∧ K < R := by sorry
