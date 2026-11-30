-- Prove2me | Theorems.hex_ab.hex_de.Thm_hasSubgaussianMGF_mono_param
-- name    : hasSubgaussianMGF_mono_param
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:50:52.90014+00:00
-- url     : https://prove2.me/theorems/abde47e9-3a40-57e7-a633-9ec67f46a333
-- title:
--   has Subgaussian MGF mono param: has Subgaussian MGF mono param
-- statement:
--   Monotonicity of the MGF sub-Gaussian parameter.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L62-L72
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L62-L72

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

theorem hasSubgaussianMGF_mono_param {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {μ : Measure Ω}
    {c d : ℝ≥0} (h : HasSubgaussianMGF X c μ) (hcd : (c : ℝ) ≤ d) :
    HasSubgaussianMGF X d μ := by sorry
