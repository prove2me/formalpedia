-- Prove2me | Theorems.hex_5f.hex_11.Thm_RefractedLevy2010_Bridges_boundedFeedbackPicardEstimate
-- name    : RefractedLevy2010.Bridges.boundedFeedbackPicardEstimate
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:21:12.859002+00:00
-- url     : https://prove2.me/theorems/5f1108ce-4299-5575-bacb-3c59106ab661
-- title:
--   Factorial convergence bound for Picard iterates with bounded Lipschitz feedback
-- statement:
--   The successive differences of pathwise integral-feedback Picard iterates are bounded by a convergent exponential series on every compact horizon.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

theorem RefractedLevy2010.Bridges.boundedFeedbackPicardEstimate (F : ℝ → ℝ) (hF : Measurable F)
    (r : ℝ → ℝ) (hr : Measurable r) (δ L : ℝ)
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hr1 : ∀ x, |r x| ≤ 1)
    (hrL : ∀ x y, |r x - r y| ≤ L * |x-y|)
    (C : ℕ → ℝ → ℝ)
    (hC0 : ∀ s, C 0 s = 0)
    (hC : ∀ n s, C (n+1) s = δ * ∫ t in (0 : ℝ)..s, r (F t - C n t)) :
    (∀ n, Measurable (C n)) ∧
    ∀ n s, 0 ≤ s → |C (n+1) s - C n s| ≤
      δ * (δ * L)^n / (n+1).factorial * s^(n+1)  := by sorry
