-- Prove2me | Theorems.hex_71.hex_43.Thm_finiteAtomicCountsAndHitsOnHalfOpenRectanglesV9
-- name    : finiteAtomicCountsAndHitsOnHalfOpenRectanglesV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T12:26:51.240647+00:00
-- url     : https://prove2.me/theorems/7143be41-5e0e-514a-b0a6-1caa77ef6ce2
-- title:
--   Represented finite lethal windows count exactly their actual atoms
-- statement:
--   On any positive-time locally finite representation by Dirac masses, a measurable time and mark rectangle evaluates to the number of represented atoms it contains. A nonzero bounded-prefix count is equivalent to existence of an actual point with time and mark in those ranges.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem finiteAtomicCountsAndHitsOnHalfOpenRectanglesV9
    {E : Type} [MeasurableSpace E] (S : Set (NNReal × E)) (M : Measure (NNReal × E))
    (hp : ∀ a ∈ S, 0 < a.1) (hf : ∀ t, {a ∈ S | a.1 ≤ t}.Finite)
    (hM : M = Measure.sum (fun a : S => Measure.dirac a.val)) :
    (∀ s t (B : Set E), MeasurableSet B →
      M (Ioc s t ×ˢ B) = ((S ∩ (Ioc s t ×ˢ B)).ncard : ENNReal)) ∧
    (∀ t (B : Set E), MeasurableSet B →
      (M (Ioc 0 t ×ˢ B) ≠ 0 ↔ ∃ a ∈ S, a.1 ≤ t ∧ a.2 ∈ B)) := by sorry
