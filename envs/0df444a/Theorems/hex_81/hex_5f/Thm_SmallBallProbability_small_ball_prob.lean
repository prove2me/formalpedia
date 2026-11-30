-- Prove2me | Theorems.hex_81.hex_5f.Thm_SmallBallProbability_small_ball_prob
-- name    : SmallBallProbability.small_ball_prob
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T14:05:45.175412+00:00
-- url     : https://prove2.me/theorems/815f509d-16fa-53fd-9d34-4bc0c73392b7
-- title:
--   Small Ball Probability: small ball prob
-- statement:
--   Small ball probability bound: For N independent non-negative random variables Xᵢ,
--       each with pdf bounded by 1, we have P(∑ Xᵢ ≤ εN) ≤ (eε)^N for ε > 0.
--
--       This follows from Markov's inequality applied to exp(-t∑Xᵢ/ε):
--       P(∑Xᵢ ≤ εN) = P(∑Xᵢ/ε ≤ N) ≤ exp(N) * E[exp(-∑Xᵢ/ε)]
--                   = exp(N) * ∏ᵢ E[exp(-Xᵢ/ε)]  (by independence)
--                   ≤ exp(N) * ε^N = (eε)^N       (using part (a) with t=1/ε)
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SmallBallProb.lean#L261-L314
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SmallBallProb.lean#L261-L314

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

theorem SmallBallProbability.small_ball_prob {ι : Type*} [Fintype ι] (X : ι → Ω → ℝ)
    [hμ : IsProbabilityMeasure μ]
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X μ)
    (hX_nn : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ X i ω)
    (hX_pdf : ∀ i, HasPDF (X i) μ volume)
    (hX_pdf_le : ∀ i, ∀ᵐ x ∂volume, pdf (X i) μ volume x ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) (hN : N = Fintype.card ι) :
    (μ {ω : Ω | (∑ i : ι, X i ω) ≤ ε * N}).toReal ≤ ((Real.exp 1 * ε : ℝ) ^ N : ℝ) := by sorry
