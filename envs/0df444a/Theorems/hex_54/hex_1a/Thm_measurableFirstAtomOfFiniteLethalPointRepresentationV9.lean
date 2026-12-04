-- Prove2me | Theorems.hex_54.hex_1a.Thm_measurableFirstAtomOfFiniteLethalPointRepresentationV9
-- name    : measurableFirstAtomOfFiniteLethalPointRepresentationV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:55:05.804988+00:00
-- url     : https://prove2.me/theorems/541ab550-8ae0-5f09-afcb-034922ba2c96
-- title:
--   A locally finite lethal point configuration has a measurable first time and first mark
-- statement:
--   Choose the earliest point of each locally finite lethal point configuration, using the cemetery value when there are none. Bounded-window hit tests make both its time and its mark measurable even when the mark space has no measurable global enumeration.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Theorems.hex_9e.hex_b4.Thm_excursionSomeMeasurableEmbeddingV9
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem measurableFirstAtomOfFiniteLethalPointRepresentationV9
    {Ω : Type} [MeasurableSpace Ω] (S : Ω → Set (NNReal × ExcursionMarkV2))
    (hf : ∀ w t, {a ∈ S w | a.1 ≤ t}.Finite)
    (hi : ∀ w, ∀ a ∈ S w, ∀ b ∈ S w, a.1 = b.1 → a = b)
    (hHit : ∀ t : NNReal, ∀ B : Set ExcursionMarkV2, MeasurableSet B →
      MeasurableSet {w | ∃ a ∈ S w, a.1 ≤ t ∧ a.2 ∈ B})
    (v : Nat → NNReal) (hv : ∀ t : NNReal, ∀ l : WithTop NNReal,
      (t : WithTop NNReal) < l → ∃ k, t ≤ v k ∧ (v k : WithTop NNReal) < l) :
    ∃ F : Ω → Option (NNReal × ExcursionMarkV2),
      (∀ w, F w = none ↔ S w = ∅) ∧
      (∀ w a, F w = some a → a ∈ S w ∧ ∀ b ∈ S w, a.1 ≤ b.1) ∧
      Measurable (fun w => match F w with | none => (⊤:WithTop NNReal) | some a => (a.1:WithTop NNReal)) ∧
      Measurable (fun w => (F w).map Prod.snd) := by sorry
