-- Prove2me | Theorems.hex_87.hex_89.Thm_Kyprianou_Ch10_Grey_weighted_integrals_from_set_integrals
-- name    : Kyprianou.Ch10.Grey.weighted_integrals_from_set_integrals
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T15:52:32.801455+00:00
-- url     : https://prove2.me/theorems/878988c2-7955-5910-b464-8fc3a3f97872
-- title:
--   Equal history restrictions give equal history-weighted integrals
-- statement:
--   Trim both with-density measures to the history sigma algebra, where the weights are measurable.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

theorem Kyprianou.Ch10.Grey.weighted_integrals_from_set_integrals {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) (m₀ : MeasurableSpace Ω) (h₀ : m₀ ≤ m)
    (U V W : Ω → ℝ≥0∞) (hU : @Measurable Ω _ m _ U) (hV : @Measurable Ω _ m _ V)
    (hW : @Measurable Ω _ m₀ _ W)
    (hEq : ∀ B : Set Ω, MeasurableSet[m₀] B → (∫⁻ w in B, U w ∂P) = ∫⁻ w in B, V w ∂P)
    (A : Set Ω) (hA : MeasurableSet[m₀] A) :
    (∫⁻ w in A, W w * U w ∂P) = ∫⁻ w in A, W w * V w ∂P := by sorry
