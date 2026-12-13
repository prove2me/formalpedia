-- Prove2me | Theorems.hex_54.hex_24.Thm_RefractedLevy2010_Bridges_feedbackLimitBounds
-- name    : RefractedLevy2010.Bridges.feedbackLimitBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:18:10.657248+00:00
-- url     : https://prove2.me/theorems/54242088-831c-5318-8a8c-45894159f195
-- title:
--   Bounded-slope correction at the ordered feedback limit
-- statement:
--   Comparison orders the smooth feedback solutions; the infimum over ramps retains the two-sided increment bounds for the continuous correction.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

theorem RefractedLevy2010.Bridges.feedbackLimitBounds (F : ℝ → ℝ) (hFm : Measurable F) (δ b : ℝ) (hδ : 0 ≤ δ)
    (V r : ℕ → ℝ → ℝ) (hVm : ∀ n, Measurable (V n)) (hrm : ∀ n, Measurable (r n))
    (hrx : ∀ n, Monotone (r n)) (hrn : ∀ z, Monotone (fun n => r n z))
    (hR : ∀ n z, 0 ≤ r n z ∧ r n z ≤ 1)
    (hrlim : ∀ z, Tendsto (fun n => r n z) atTop (𝓝 (if b < z then (1 : ℝ) else 0)))
    (heq : ∀ n t, 0 ≤ t → V n t = F t - δ * ∫ s in (0 : ℝ)..t, r n (V n s)) :
    ∃ U : ℝ → ℝ, Measurable U ∧ (∀ t ≥ 0, Tendsto (fun n => V n t) atTop (𝓝 (U t))) ∧
      (∀ t s : ℝ, 0 ≤ t → t ≤ s → 0 ≤ (F s-U s)-(F t-U t) ∧
        (F s-U s)-(F t-U t) ≤ δ*(s-t))  := by sorry
