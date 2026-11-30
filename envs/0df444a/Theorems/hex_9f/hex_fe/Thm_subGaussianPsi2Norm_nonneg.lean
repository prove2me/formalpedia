-- Prove2me | Theorems.hex_9f.hex_fe.Thm_subGaussianPsi2Norm_nonneg
-- name    : subGaussianPsi2Norm_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:51:02.182188+00:00
-- url     : https://prove2.me/theorems/9ffea81d-2c48-53b8-b3e3-d864f77723e4
-- title:
--   sub Gaussian Psi2 Norm nonneg: sub Gaussian Psi2 Norm nonneg
-- statement:
--   The sub Gaussian Psi2 Norm nonneg construction uses the sub Gaussian Psi2 Norm nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L94-L97
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L94-L97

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

theorem subGaussianPsi2Norm_nonneg {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {μ : Measure Ω} (hfin : HasFiniteSubGaussianPsi2Norm X μ) :
    0 ≤ subGaussianPsi2Norm X μ := by sorry
