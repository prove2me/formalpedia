-- Prove2me | Theorems.hex_b4.hex_5d.Thm_IsSubGaussianProcess_mono
-- name    : IsSubGaussianProcess.mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:55:42.918143+00:00
-- url     : https://prove2.me/theorems/b45d1dfc-255f-5807-9002-02ff5f5df62e
-- title:
--   Is Sub Gaussian Process: mono
-- statement:
--   If σ ≤ σ', then σ-sub-Gaussian implies σ'-sub-Gaussian.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L424-L435
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L424-L435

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

theorem IsSubGaussianProcess.mono {μ : Measure Ω} {X : A → Ω → ℝ} {σ σ' : ℝ}
    (h : IsSubGaussianProcess μ X σ) (hσ : 0 ≤ σ) (hσ' : σ ≤ σ') :
    IsSubGaussianProcess μ X σ' := by sorry
