-- Prove2me | Theorems.hex_ba.hex_49.Thm_AvramDividend_Classical_avram_a07_lsc_measurable_measure_of_finite_exhaustion
-- name    : AvramDividend.Classical.avram_a07_lsc_measurable_measure_of_finite_exhaustion
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:23:14.943174+00:00
-- url     : https://prove2.me/theorems/ba497d7e-b6b4-5857-894a-b81fe6193a4a
-- title:
--   Measurability of a random measure from finite exhaustion and generating pi-system evaluations
-- statement:
--   A measure-valued family is measurable whenever its restrictions along a monotone finite exhaustion have measurable generating-pi-system evaluations and measurable total masses. Apply the finite-measure pi-system theorem on each restriction, then continuity from below. This is the monotone-class bridge from rectangle counts to arbitrary measurable regions for the LevyStochCalc PRM.
-- source:
--   Monotone class argument using Mathlib finite-measure pi-system measurability.

import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Restrict
open MeasureTheory Set
open scoped ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_a07_lsc_measurable_measure_of_finite_exhaustion
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (M : Ω → Measure E) (S : Set (Set E))
    (hgen : (inferInstance : MeasurableSpace E) = MeasurableSpace.generateFrom S)
    (hpi : IsPiSystem S) (C : ℕ → Set E)
    (hC : ∀ n, MeasurableSet (C n)) (hmono : Monotone C)
    (hcover : (⋃ n, C n) = univ)
    (hfinite : ∀ n ω, M ω (C n) < ⊤)
    (hbasic : ∀ n A, A ∈ S → Measurable (fun ω => M ω (A ∩ C n)))
    (htotal : ∀ n, Measurable (fun ω => M ω (C n))) :
    Measurable M := by sorry
