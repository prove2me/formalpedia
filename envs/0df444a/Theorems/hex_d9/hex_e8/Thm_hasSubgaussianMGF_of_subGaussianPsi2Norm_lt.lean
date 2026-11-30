-- Prove2me | Theorems.hex_d9.hex_e8.Thm_hasSubgaussianMGF_of_subGaussianPsi2Norm_lt
-- name    : hasSubgaussianMGF_of_subGaussianPsi2Norm_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:51:03.202789+00:00
-- url     : https://prove2.me/theorems/d9e89763-d2f7-566a-83da-64ad7803eb78
-- title:
--   has Subgaussian MGF of sub Gaussian Psi2 Norm lt: has Subgaussian MGF of sub Gaussian Psi2 Norm lt
-- statement:
--   The has Subgaussian MGF of sub Gaussian Psi2 Norm lt construction uses the has Subgaussian MGF of sub Gaussian Psi2 Norm lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L111-L122
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L111-L122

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

theorem hasSubgaussianMGF_of_subGaussianPsi2Norm_lt {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} {R : ℝ}
    (hfin : HasFiniteSubGaussianPsi2Norm X μ)
    (hR : subGaussianPsi2Norm X μ < R) :
    HasSubgaussianMGF X ⟨R ^ 2, sq_nonneg R⟩ μ := by sorry
