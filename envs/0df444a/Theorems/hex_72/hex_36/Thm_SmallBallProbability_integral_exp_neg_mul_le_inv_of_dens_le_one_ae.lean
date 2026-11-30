-- Prove2me | Theorems.hex_72.hex_36.Thm_SmallBallProbability_integral_exp_neg_mul_le_inv_of_dens_le_one_ae
-- name    : SmallBallProbability.integral_exp_neg_mul_le_inv_of_dens_le_one_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:33:37.067668+00:00
-- url     : https://prove2.me/theorems/723610be-47c6-5731-ade5-159cfcd474fc
-- title:
--   Small Ball Probability: integral exp neg mul le inv of dens le one ae
-- statement:
--   Variant with a.e. conditions: For a function f : ℝ → ℝ≥0∞ bounded by 1 a.e.
--       and equal to 0 a.e. on (-∞, 0), the integral of f(x).toReal * exp(-tx) is at most 1/t.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SmallBallProb.lean#L124-L197
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SmallBallProb.lean#L124-L197

import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Density
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay
import Definitions.hex_7d.hex_dc.Def_SLT_SmallBallProb
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
open SmallBallProbability
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem SmallBallProbability.integral_exp_neg_mul_le_inv_of_dens_le_one_ae
    {f : ℝ → ℝ≥0∞} (hf_meas : Measurable f)
    (hf_le : ∀ᵐ x ∂volume, f x ≤ 1)
    (hf_supp : ∀ᵐ x ∂volume, x < 0 → f x = 0)
    (t : ℝ) (ht : 0 < t) :
    ∫ x : ℝ, (f x).toReal * exp (-t * x) ≤ 1 / t := by sorry
