-- Prove2me | Theorems.hex_63.hex_df.Thm_subGaussian_tail_bound_one_sided
-- name    : subGaussian_tail_bound_one_sided
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:51:17.806441+00:00
-- url     : https://prove2.me/theorems/63dfcf2d-b813-538b-aaf5-904dc7cf7507
-- title:
--   sub Gaussian tail bound one sided: sub Gaussian tail bound one sided
-- statement:
--   Chernoff bound: for any sub-Gaussian increment, P(X_s - X_t ≥ u) ≤ exp(-u²/(2σ²d(s,t)²)).
--       This is the one-sided tail bound.
--       Note: In a PseudoMetricSpace, we require dist s t > 0 explicitly (unlike MetricSpace
--       where this follows from s ≠ t).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L447-L469
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L447-L469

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

theorem subGaussian_tail_bound_one_sided {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : A → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hX : IsSubGaussianProcess μ X σ)
    (s t : A) (u : ℝ) (hu : 0 < u) (hd : 0 < dist s t)
    (h_int : ∀ l : ℝ, Integrable (fun ω => exp (l * (X s ω - X t ω))) μ) :
    (μ {ω | X s ω - X t ω ≥ u}).toReal ≤ exp (-u^2 / (2 * σ^2 * (dist s t)^2)) := by sorry
