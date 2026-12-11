-- Prove2me | Theorems.hex_4c.hex_3f.Thm_Loeffen2008_Bridges_discountedLiveStepCashBound
-- name    : Loeffen2008.Bridges.discountedLiveStepCashBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T23:51:27.695522+00:00
-- url     : https://prove2.me/theorems/4c3fe612-ccf2-5168-b5fd-7499a6fd8907
-- title:
--   Expected dividend and residual value bound on a live time step
-- statement:
--   Condition on the live starting state, use independent stationary increments to average the test function, and charge cash only on a live next step.
-- source:
--   Loeffen (2008), Lemma 4; https://arxiv.org/abs/0811.1862

import Mathlib
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

theorem Loeffen2008.Bridges.discountedLiveStepCashBound {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : AvramDividend.Classical.SpectrallyNegativeLevy P 𝓕)
    (s t : ℝ≥0) (hst : s ≤ t) (Y Ynext : Ω → ℝ) (Cash : Ω → ℝ≥0∞)
    (hY : Measurable[𝓕 s] Y) (hYnext : Measurable Ynext) (hCash : Measurable Cash)
    (live next : Set Ω) (hLive : MeasurableSet[𝓕 s] live) (hNext : MeasurableSet next)
    (hInclude : next ⊆ live) (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (d₀ d₁ ε : ℝ≥0∞)
    (hPath : ∀ ω ∈ next,
      Cash ω + f (Ynext ω) ≤ f (Y ω + (X.X t ω-X.X s ω)))
    (hStep : ∀ ω ∈ live, d₁*(∫⁻ w, f (Y ω+X.X (t-s) w) ∂P) ≤ d₀*f (Y ω)+ε) :
    (∫⁻ ω, if ω ∈ next then d₁*Cash ω else 0 ∂P) +
      (∫⁻ ω, if ω ∈ next then d₁*f (Ynext ω) else 0 ∂P) ≤
    (∫⁻ ω, if ω ∈ live then d₀*f (Y ω) else 0 ∂P) + ε := by sorry
