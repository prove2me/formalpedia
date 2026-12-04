-- Prove2me | Theorems.hex_b4.hex_e6.Thm_stoppedReferenceStateRetainsSimpleAtomsAndRestrictionV9
-- name    : stoppedReferenceStateRetainsSimpleAtomsAndRestrictionV9
-- status  : Open
-- author  : @WillR
-- created : 2026-12-03T12:27:00.99869+00:00
-- url     : https://prove2.me/theorems/b4e62603-e1e1-54ee-a3dc-27c6debd03e1
-- title:
--   The pushed-forward stopped reference state retains its exact point geometry
-- statement:
--   A reference Poisson state retains its simple positive point labels and strict stopped restriction after passing to its observed state space.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Theorems.hex_17.hex_82.Thm_atomicMeasureEqualityTransfersByCountableTestsV9
import Theorems.hex_1c.hex_3a.Thm_restrictDiracSetSumEqualsIntersectedPointSetV9
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Measure.Prod
import Theorems.hex_5d.hex_ab.Thm_simpleLocallyFinitePointGeometryTransfersByLawV10
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem stoppedReferenceStateRetainsSimpleAtomsAndRestrictionV9
    {W E J : Type} [MeasurableSpace W] [MeasurableSpace E] [MeasurableSpace J]
    [MeasurableSpace.CountablySeparated E]
    (R : Measure W) (N : W → Measure E) (L : W → WithTop NNReal) (M : W → J)
    (hN : Measurable N) (hL : Measurable L) (hM : Measurable M)
    (clock : E → NNReal) (hClock : Measurable clock)
    (v : Nat → NNReal)
    (hDense : ∀ a : NNReal, ∀ l : WithTop NNReal, (a : WithTop NNReal) < l →
      ∃ k : Nat, a ≤ v k ∧ (v k : WithTop NNReal) < l)
    (D : Nat → Set E) (hD : ∀ j, MeasurableSet (D j))
    (hSep : ∀ x y : E, (∀ j, x ∈ D j ↔ y ∈ D j) → x = y)
    (S : Nat → Set E) (hS : ∀ j, MeasurableSet (S j)) (hMono : Monotone S)
    (hCover : ⋃ j, S j = Set.univ)
    (hFinite : ∀ k, ∀ᵐ w ∂ R, N w (S k) ≠ ⊤)
    (hAtomic : ∀ᵐ w ∂ R, ∃ A : Set E, A.Countable ∧ (∀ a ∈ A, 0 < clock a) ∧
      (∀ a ∈ A, ∀ b ∈ A, clock a = clock b → a = b) ∧
      N w = Measure.sum (fun a : A => Measure.dirac a.val)) :
    let C (w : W) := (N w).restrict {a | (clock a : WithTop NNReal) < L w}
    let f (w : W) := (N w,L w,M w,C w)
    ∀ᵐ z ∂ Measure.map f R, ∃ A : Set E, A.Countable ∧ (∀ a ∈ A, 0 < clock a) ∧
      (∀ a ∈ A, ∀ b ∈ A, clock a = clock b → a = b) ∧
      z.1 = Measure.sum (fun a : A => Measure.dirac a.val) ∧
      z.2.2.2 = z.1.restrict {a | (clock a : WithTop NNReal) < z.2.1} := by sorry
