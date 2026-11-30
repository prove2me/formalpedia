-- Prove2me | Theorems.hex_7e.hex_09.Thm_integral_abs_eq_zero_of_ae_eq_zero
-- name    : integral_abs_eq_zero_of_ae_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:52:05.681296+00:00
-- url     : https://prove2.me/theorems/7e09b3e3-487f-5a40-b3fe-86a20e409885
-- title:
--   integral abs eq zero of ae eq zero: integral abs eq zero of ae eq zero
-- statement:
--   If Y = 0 a.e., then ∫|Y| = 0.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L675-L680
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L675-L680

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

theorem integral_abs_eq_zero_of_ae_eq_zero {μ : Measure Ω} {Y : Ω → ℝ}
    (hY_ae : Y =ᵐ[μ] (fun _ => 0)) : ∫ ω, |Y ω| ∂μ = 0 := by sorry
