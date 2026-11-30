-- Prove2me | Theorems.hex_60.hex_c1.Thm_hasSubgaussianMGF_of_subGaussianPsi2Norm_le
-- name    : hasSubgaussianMGF_of_subGaussianPsi2Norm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:51:03.642615+00:00
-- url     : https://prove2.me/theorems/60c1d92f-3e7f-5e5f-95ab-375483840dc2
-- title:
--   has Subgaussian MGF of sub Gaussian Psi2 Norm le: has Subgaussian MGF of sub Gaussian Psi2 Norm le
-- statement:
--   The has Subgaussian MGF of sub Gaussian Psi2 Norm le construction uses the has Subgaussian MGF of sub Gaussian Psi2 Norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L124-L155
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L124-L155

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

theorem hasSubgaussianMGF_of_subGaussianPsi2Norm_le {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} {R : ℝ}
    (hfin : HasFiniteSubGaussianPsi2Norm X μ) (hR : subGaussianPsi2Norm X μ ≤ R) :
    HasSubgaussianMGF X ⟨R ^ 2, sq_nonneg R⟩ μ := by sorry
