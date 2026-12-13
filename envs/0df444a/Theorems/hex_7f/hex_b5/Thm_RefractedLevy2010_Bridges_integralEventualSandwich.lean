-- Prove2me | Theorems.hex_7f.hex_b5.Thm_RefractedLevy2010_Bridges_integralEventualSandwich
-- name    : RefractedLevy2010.Bridges.integralEventualSandwich
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:22:34.005015+00:00
-- url     : https://prove2.me/theorems/7fb5ed74-37b3-5000-869a-e444b65db123
-- title:
--   Eventual pathwise sandwich gives approximate integral bounds
-- statement:
--   Clamp the bounded test functions between measurable lower and upper bounds. The clamped differences vanish eventually almost surely and dominated convergence removes them.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem RefractedLevy2010.Bridges.integralEventualSandwich {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (f : ℕ → Ω → ℝ) (L U : Ω → ℝ)
    (hf : ∀ n, Measurable (f n)) (hL : Measurable L) (hU : Measurable U)
    (hb : ∀ n ω, 0 ≤ f n ω ∧ f n ω ≤ 1)
    (hLU : ∀ ω, 0 ≤ L ω ∧ L ω ≤ U ω ∧ U ω ≤ 1)
    (h : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, L ω ≤ f n ω ∧ f n ω ≤ U ω)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n in atTop,
      (∫ ω, L ω ∂P) - η < (∫ ω, f n ω ∂P) ∧
      (∫ ω, f n ω ∂P) < (∫ ω, U ω ∂P) + η  := by sorry
