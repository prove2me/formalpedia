-- Prove2me | Theorems.hex_6a.hex_29.Thm_integral_abs_subGaussian_zero
-- name    : integral_abs_subGaussian_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:52:08.911984+00:00
-- url     : https://prove2.me/theorems/6a29b42f-4592-5d2e-9ff9-65174f30d62e
-- title:
--   integral abs sub Gaussian zero: integral abs sub Gaussian zero
-- statement:
--   Integral of absolute value of sub-Gaussian increment with variance proxy 0.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L683-L692
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L683-L692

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

theorem integral_abs_subGaussian_zero {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ}
    (hY_mgf_le_one : ∀ l : ℝ, μ[fun ω => exp (l * Y ω)] ≤ 1)
    (hY_int_exp : ∀ l : ℝ, Integrable (fun ω => exp (l * Y ω)) μ) :
    ∫ ω, |Y ω| ∂μ = 0 := by sorry
