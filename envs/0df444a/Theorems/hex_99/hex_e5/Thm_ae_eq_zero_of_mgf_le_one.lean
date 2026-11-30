-- Prove2me | Theorems.hex_99.hex_e5.Thm_ae_eq_zero_of_mgf_le_one
-- name    : ae_eq_zero_of_mgf_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:49:42.066942+00:00
-- url     : https://prove2.me/theorems/99e5cb91-1b43-5ad5-9917-46fb5104a00f
-- title:
--   ae eq zero of mgf le one: ae eq zero of mgf le one
-- statement:
--   A random variable with MGF bounded by 1 for all λ is zero a.s.
--
--       Key lemma for the degenerate case of sub-Gaussian processes with zero variance proxy.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L543-L672
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L543-L672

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

theorem ae_eq_zero_of_mgf_le_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ}
    (hY_mgf : ∀ l : ℝ, μ[fun ω => exp (l * Y ω)] ≤ 1)
    (hY_int_exp_pos : ∀ l : ℝ, 0 < l → Integrable (fun ω => exp (l * Y ω)) μ)
    (hY_int_exp_neg : ∀ l : ℝ, l < 0 → Integrable (fun ω => exp (l * Y ω)) μ) :
    Y =ᵐ[μ] (fun _ => 0) := by sorry
