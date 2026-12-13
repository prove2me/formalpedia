-- Prove2me | Theorems.hex_86.hex_e6.Thm_RefractedLevy2010_Bridges_boundedFeedbackPicardLimit
-- name    : RefractedLevy2010.Bridges.boundedFeedbackPicardLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:27:18.233161+00:00
-- url     : https://prove2.me/theorems/86e696e9-64c8-5f40-bd4b-f3b39e981594
-- title:
--   Convergence of Picard iteration for bounded Lipschitz feedback
-- statement:
--   The factorial estimate gives pointwise Picard limits. Dominated convergence yields the integral equation at every nonnegative time.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

theorem RefractedLevy2010.Bridges.boundedFeedbackPicardLimit (F : ℝ → ℝ) (hF : Measurable F)
    (r : ℝ → ℝ) (hr : Continuous r) (δ L : ℝ)
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hr1 : ∀ x, |r x| ≤ 1)
    (hrL : ∀ x y, |r x - r y| ≤ L * |x-y|)
    (C : ℕ → ℝ → ℝ)
    (hC0 : ∀ s, C 0 s = 0)
    (hC : ∀ n s, C (n+1) s = δ * ∫ t in (0 : ℝ)..s, r (F t - C n t)) :
    ∃ c : ℝ → ℝ, Measurable c ∧ (∀ s ≥ 0, Tendsto (fun n => C n s) atTop (𝓝 (c s))) ∧
      ∀ s ≥ 0, c s = δ * ∫ t in (0 : ℝ)..s, r (F t - c t)  := by sorry
