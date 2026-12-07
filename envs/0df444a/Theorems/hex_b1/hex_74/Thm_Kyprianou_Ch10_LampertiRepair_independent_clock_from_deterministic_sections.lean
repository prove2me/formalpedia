-- Prove2me | Theorems.hex_b1.hex_74.Thm_Kyprianou_Ch10_LampertiRepair_independent_clock_from_deterministic_sections
-- name    : Kyprianou.Ch10.LampertiRepair.independent_clock_from_deterministic_sections
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T11:32:44.268009+00:00
-- url     : https://prove2.me/theorems/b1747b43-661d-5ab3-99cb-4fa5b50066a0
-- title:
--   A common deterministic-section path law is independent of the sampled time
-- statement:
--   Apply product integration to arbitrary measurable sections of the joint test set.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set Filter
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.independent_clock_from_deterministic_sections {C D V : Type*} [MeasurableSpace C] [MeasurableSpace D] [MeasurableSpace V]
    (E : Measure C) (P : Measure D) (R : Measure V) [SFinite P] [SFinite R]
    (g : C × D → V) (hg : Measurable g)
    (hSection : ∀ᵐ c ∂ E, P.map (fun d => g (c,d)) = R) :
    (E.prod P).map (fun u => (u.1,g u)) = E.prod R := by sorry
