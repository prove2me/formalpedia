-- Prove2me | Theorems.hex_d1.hex_d5.Thm_bernstein_two_sided_of_cgf_bound
-- name    : bernstein_two_sided_of_cgf_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:06:19.592734+00:00
-- url     : https://prove2.me/theorems/d1d50c24-8d58-5565-8a24-039d9f092229
-- title:
--   bernstein two sided of cgf bound: bernstein two sided of cgf bound
-- statement:
--   A two-sided Bernstein tail bound from a local quadratic CGF estimate.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L232-L282
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L232-L282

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

theorem bernstein_two_sided_of_cgf_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} {v b C t : ℝ}
    (hC : 0 < C) (hv : 0 < v) (hb : 0 < b)
    (hcgf : ∀ l : ℝ, |l| ≤ (2 * C * b)⁻¹ → cgf Y μ l ≤ C * l ^ 2 * v)
    (hint : ∀ l : ℝ, |l| ≤ (2 * C * b)⁻¹ →
      Integrable (fun ω => exp (l * Y ω)) μ) (ht : 0 ≤ t) :
    (μ {ω | t ≤ |Y ω|}).toReal ≤
      2 * exp (-(1 / (4 * C)) * min (t ^ 2 / v) (t / b)) := by sorry
