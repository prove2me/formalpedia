-- Prove2me | Theorems.hex_a4.hex_9d.Thm_firstLocallyFiniteMarkDetectedByCountableRacesV9
-- name    : firstLocallyFiniteMarkDetectedByCountableRacesV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:48:41.628884+00:00
-- url     : https://prove2.me/theorems/a49df9a4-e15b-5a0b-bf57-58b952a03791
-- title:
--   Countable window races identify the first mark of a locally finite configuration
-- statement:
--   For a configuration with finitely many points before each finite time and no coincident time labels, its first mark belongs to B exactly when some cutoff sees a B point and still sees no point outside B. The cutoffs may be taken from any countable family dense from above. This tests first marks using only ordinary point counts.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem firstLocallyFiniteMarkDetectedByCountableRacesV9
    {E : Type} (S : Set (NNReal × E))
    (hf : ∀ t : NNReal, {a ∈ S | a.1 ≤ t}.Finite)
    (hi : ∀ a ∈ S, ∀ b ∈ S, a.1 = b.1 → a = b)
    (a : NNReal × E) (ha : a ∈ S) (hmin : ∀ b ∈ S, a.1 ≤ b.1)
    (v : Nat → NNReal) (hv : ∀ t : NNReal, ∀ l : WithTop NNReal, (t : WithTop NNReal) < l →
      ∃ k : Nat, t ≤ v k ∧ (v k : WithTop NNReal) < l) (B : Set E) :
    a.2 ∈ B ↔ ∃ k : Nat,
      (∃ b ∈ S, b.1 ≤ v k ∧ b.2 ∈ B) ∧
      ¬ (∃ b ∈ S, b.1 ≤ v k ∧ b.2 ∉ B) := by sorry
