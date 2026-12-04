-- Prove2me | Theorems.hex_85.hex_c6.Thm_stoppedRestrictionIdentityTransfersByAtomicTestsV9
-- name    : stoppedRestrictionIdentityTransfersByAtomicTestsV9
-- status  : Open
-- author  : @WillR
-- created : 2026-12-03T12:27:00.299245+00:00
-- url     : https://prove2.me/theorems/85c635b2-0aa3-5921-9c8c-d6f42596a478
-- title:
--   Stopped atomic restriction survives change of state space
-- statement:
--   Equality of a stopped random measure and the corresponding strict restriction transfers to a new state space when both measures have the required atomic representations.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Theorems.hex_17.hex_82.Thm_atomicMeasureEqualityTransfersByCountableTestsV9
import Theorems.hex_1c.hex_3a.Thm_restrictDiracSetSumEqualsIntersectedPointSetV9
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem stoppedRestrictionIdentityTransfersByAtomicTestsV9
    {Ω W E : Type} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace E]
    (P : Measure Ω) (f : Ω → W) (hf : Measurable f)
    (clock : E → NNReal) (hClock : Measurable clock)
    (v : Nat → NNReal) (hDense : ∀ a : NNReal, ∀ l : WithTop NNReal, (a : WithTop NNReal) < l →
      ∃ k : Nat, a ≤ v k ∧ (v k : WithTop NNReal) < l)
    (L : W → WithTop NNReal) (hL : Measurable L)
    (N C : W → Measure E) (hN : Measurable N) (hC : Measurable C)
    (D : Nat → Set E) (hD : ∀ j, MeasurableSet (D j))
    (hSep : ∀ x y : E, (∀ j, x ∈ D j ↔ y ∈ D j) → x = y)
    (S : Nat → Set E) (hS : ∀ j, MeasurableSet (S j))
    (hCover : ⋃ j, S j = Set.univ)
    (hSource : ∀ᵐ w ∂P, C (f w) = (N (f w)).restrict {a | (clock a : WithTop NNReal) < L (f w)})
    (hFinite : ∀ᵐ z ∂(Measure.map f P), ∀ j, N z (S j) ≠ ⊤ ∧ C z (S j) ≠ ⊤)
    (hAtomic : ∀ᵐ z ∂(Measure.map f P), ∃ A A' : Set E,
      N z = Measure.sum (fun a : A => Measure.dirac a.val) ∧
      C z = Measure.sum (fun a : A' => Measure.dirac a.val)) :
    ∀ᵐ z ∂(Measure.map f P), C z = (N z).restrict {a | (clock a : WithTop NNReal) < L z} := by sorry
