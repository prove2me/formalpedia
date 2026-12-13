-- Prove2me | Theorems.hex_b7.hex_2d.Thm_RefractedLevy2010_Bridges_monotoneFeedbackLimit
-- name    : RefractedLevy2010.Bridges.monotoneFeedbackLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:59:33.287558+00:00
-- url     : https://prove2.me/theorems/b72dbfdd-785a-5f49-9bca-0ce5ff96812e
-- title:
--   Hard refraction from increasing smoothed feedback for a positive-derivative driver
-- statement:
--   Pathwise comparison gives a decreasing sequence of smoothed solutions. The positive a.e. driver derivative dominates the regulator slope, so the limit spends zero time at the threshold and satisfies the exact equation.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

theorem RefractedLevy2010.Bridges.monotoneFeedbackLimit (F : ℝ → ℝ) (δ d b : ℝ) (hδ : 0 ≤ δ) (hd : δ < d)
    (hF : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), HasDerivAt F d t)
    (V r : ℕ → ℝ → ℝ) (hVm : ∀ n, Measurable (V n)) (hrm : ∀ n, Measurable (r n))
    (hrx : ∀ n, Monotone (r n)) (hrn : ∀ z, Monotone (fun n => r n z))
    (hR : ∀ n z, 0 ≤ r n z ∧ r n z ≤ 1)
    (hrlim : ∀ z, Tendsto (fun n => r n z) atTop (𝓝 (if b < z then (1 : ℝ) else 0)))
    (heq : ∀ n t, 0 ≤ t → V n t = F t - δ * ∫ s in (0 : ℝ)..t, r n (V n s)) :
    ∃ U : ℝ → ℝ, Measurable U ∧ (∀ t ≥ 0, Tendsto (fun n => V n t) atTop (𝓝 (U t))) ∧
      (∀ t ≥ 0, U t = F t - δ * ∫ s in (0 : ℝ)..t, if b < U s then (1 : ℝ) else 0)  := by sorry
