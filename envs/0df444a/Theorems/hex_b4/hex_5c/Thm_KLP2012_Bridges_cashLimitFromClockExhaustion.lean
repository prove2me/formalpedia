-- Prove2me | Theorems.hex_b4.hex_5c.Thm_KLP2012_Bridges_cashLimitFromClockExhaustion
-- name    : KLP2012.Bridges.cashLimitFromClockExhaustion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:50:30.781821+00:00
-- url     : https://prove2.me/theorems/b45c6e61-1d6f-56c2-9724-ed3c8864e8a0
-- title:
--   Pass to the full discounted dividend cash as finite clocks exhaust the ruin clock
-- statement:
--   The pathwise indicators converge eventually at every strictly pre-ruin time; exponential discount and bounded rate supply an integrable envelope.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.cashLimitFromClockExhaustion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (δ q : ℝ) (hδ : 0 ≤ δ) (hq : 0 < q)
    (rate : ℝ → Ω → ℝ) (hm : Measurable (Function.uncurry rate))
    (hRate : ∀ t ω,0 ≤ rate t ω ∧ rate t ω ≤ δ)
    (τ : Ω → ℝ≥0∞) (hτ : Measurable τ)
    (θ : ℕ → Ω → ℝ≥0∞) (hθ : ∀ n,Measurable (θ n))
    (hLe : ∀ n ω,θ n ω ≤ τ ω)
    (hCover : ∀ ω t,0 ≤ t → ENNReal.ofReal t < τ ω → ∀ᶠ n in atTop,ENNReal.ofReal t < θ n ω)
    (B : ℝ)
    (hBudget : ∀ n,
      (∫ ω,∫ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < θ n ω},Real.exp (-q*t)*rate t ω ∂volume ∂P) ≤ B) :
    (∫ ω,∫ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < τ ω},Real.exp (-q*t)*rate t ω ∂volume ∂P) ≤ B  := by sorry
