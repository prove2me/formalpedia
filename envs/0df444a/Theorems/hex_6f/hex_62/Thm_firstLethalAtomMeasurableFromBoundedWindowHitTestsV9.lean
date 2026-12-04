-- Prove2me | Theorems.hex_6f.hex_62.Thm_firstLethalAtomMeasurableFromBoundedWindowHitTestsV9
-- name    : firstLethalAtomMeasurableFromBoundedWindowHitTestsV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:51:34.39215+00:00
-- url     : https://prove2.me/theorems/6f6218f6-12ed-509e-a208-32d8a0ad3cf1
-- title:
--   Measurability of the time and mark of the first lethal excursion
-- statement:
--   A first atom tested by bounded-window hit and avoidance events has a measurable time and a measurable optional mark, including the empty-configuration case. The construction requires no measurability assumption on the entire point-set enumeration and applies to the sigma algebra of just the lethal restriction.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Theorems.hex_9e.hex_b4.Thm_excursionSomeMeasurableEmbeddingV9
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Set Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem firstLethalAtomMeasurableFromBoundedWindowHitTestsV9
    {Ω : Type} [MeasurableSpace Ω] (S : Ω → Set (NNReal × ExcursionMarkV2))
    (first : Ω → Option (NNReal × ExcursionMarkV2))
    (v : Nat → NNReal)
    (hHit : ∀ t : NNReal, ∀ B : Set ExcursionMarkV2, MeasurableSet B →
      MeasurableSet {w | ∃ a ∈ S w, a.1 ≤ t ∧ a.2 ∈ B})
    (hEmpty : ∀ w, first w = none ↔ S w = ∅)
    (hFirst : ∀ w a, first w = some a → a ∈ S w ∧ ∀ b ∈ S w, a.1 ≤ b.1)
    (hRace : ∀ w a, first w = some a → ∀ B : Set ExcursionMarkV2,
      a.2 ∈ B ↔ ∃ k : Nat, (∃ b ∈ S w, b.1 ≤ v k ∧ b.2 ∈ B) ∧
        ¬ (∃ b ∈ S w, b.1 ≤ v k ∧ b.2 ∉ B)) :
    Measurable (fun w => match first w with | none => (⊤ : WithTop NNReal)
                                            | some a => (a.1 : WithTop NNReal)) ∧
    Measurable (fun w => (first w).map Prod.snd) := by sorry
