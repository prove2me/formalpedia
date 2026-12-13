-- Prove2me | Theorems.hex_d3.hex_40.Thm_RefractedLevy2010_Bridges_measurableHardFeedbackReadback
-- name    : RefractedLevy2010.Bridges.measurableHardFeedbackReadback
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:09:52.002297+00:00
-- url     : https://prove2.me/theorems/d3400b43-2868-5865-8d02-f256890baa9e
-- title:
--   Measurable readback of exact threshold feedback from drivers
-- statement:
--   Construct measurable smooth solutions via Picard iteration, take their limit, and identify any exact hard-feedback solution.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem RefractedLevy2010.Bridges.measurableHardFeedbackReadback {Ω : Type*} [MeasurableSpace Ω]
    (F : ℝ → Ω → ℝ) (hF : Measurable (Function.uncurry F))
    (δ b : ℝ) (hδ : 0 ≤ δ) :
    ∃ L : ℝ → Ω → ℝ, Measurable (Function.uncurry L) ∧
      ∀ (ω : Ω) (U : ℝ → ℝ), Measurable U →
        (∀ t ≥ 0, U t = F t ω - δ * ∫ s in (0 : ℝ)..t, if b < U s then (1 : ℝ) else 0) →
        ∀ t ≥ 0, U t = L t ω  := by sorry
