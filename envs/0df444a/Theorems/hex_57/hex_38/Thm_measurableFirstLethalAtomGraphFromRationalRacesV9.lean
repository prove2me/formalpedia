-- Prove2me | Theorems.hex_57.hex_38.Thm_measurableFirstLethalAtomGraphFromRationalRacesV9
-- name    : measurableFirstLethalAtomGraphFromRationalRacesV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:47:20.135195+00:00
-- url     : https://prove2.me/theorems/57381796-0560-52b5-ab15-0629896b76c0
-- title:
--   The first lethal mark and time have a measurable graph of countable tests
-- statement:
--   A killing time and its optional terminal mark are uniquely determined by a countable system of marked Poisson window tests. Survival is absence of lethal points before each cutoff. A terminal mark belongs to a separating set when a window hits that lethal subset but not the complementary lethal subset. The resulting graph is measurable even without a globally measurable decoder.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Theorems.hex_9e.hex_b4.Thm_excursionSomeMeasurableEmbeddingV9
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Set Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem measurableFirstLethalAtomGraphFromRationalRacesV9
    (I : Set ExcursionMarkV2) (hI : MeasurableSet I)
    (D : Nat → Set ExcursionMarkV2) (hD : ∀ j, MeasurableSet (D j))
    (hSep : ∀ a b : ExcursionMarkV2, (∀ j, a ∈ D j ↔ b ∈ D j) → a = b)
    (v : Nat → NNReal) (hv : ∀ t : NNReal, ∀ l : WithTop NNReal,
      (t : WithTop NNReal) < l → ∃ k, t ≤ v k ∧ (v k : WithTop NNReal) < l) :
    let Good (N : Measure (NNReal × ExcursionMarkV2)) (l : WithTop NNReal) (J : Option ExcursionMarkV2) :=
      (∀ k, (v k : WithTop NNReal) < l ↔ N (Ioc 0 (v k) ×ˢ I) = 0) ∧
      (J = none ↔ l = ⊤) ∧
      (∀ j, J ∈ Option.some '' D j ↔ ∃ k, N (Ioc 0 (v k) ×ˢ (I ∩ D j)) ≠ 0 ∧
          N (Ioc 0 (v k) ×ˢ (I ∩ (D j)ᶜ)) = 0)
    MeasurableSet {z : Measure (NNReal × ExcursionMarkV2) × WithTop NNReal × Option ExcursionMarkV2 |
      Good z.1 z.2.1 z.2.2} ∧
      ∀ N l J l' J', Good N l J → Good N l' J' → l = l' ∧ J = J' := by sorry
