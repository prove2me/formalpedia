-- Prove2me | Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm
-- name    : IsSubGaussianProcess.symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:49:42.161424+00:00
-- url     : https://prove2.me/theorems/c9856c36-3fb7-5f7f-8066-3f00eaa6c99d
-- title:
--   Is Sub Gaussian Process: symm
-- statement:
--   Sub-Gaussian processes are symmetric in the parameter.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L418-L421
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L418-L421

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

theorem IsSubGaussianProcess.symm {μ : Measure Ω} {X : A → Ω → ℝ} {σ : ℝ}
    (h : IsSubGaussianProcess μ X σ) (s t : A) (l : ℝ) :
    μ[fun ω => exp (l * (X t ω - X s ω))] ≤ exp (l^2 * σ^2 * (dist t s)^2 / 2) := by sorry
