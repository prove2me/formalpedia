-- Prove2me | Theorems.hex_74.hex_5a.Thm_measurableFiniteCutoffsExhaustLifetimeV9
-- name    : measurableFiniteCutoffsExhaustLifetimeV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:55:19.058702+00:00
-- url     : https://prove2.me/theorems/745a0698-78af-52c4-a8c8-4dcb5c491462
-- title:
--   Finite grid cutoffs below a positive lifetime
-- statement:
--   Construct measurable, finite-valued clock levels increasing to the lifetime from below.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem measurableFiniteCutoffsExhaustLifetimeV9
    (v : Nat → NNReal)
    (hDense : ∀ a : NNReal, ∀ l : WithTop NNReal, (a : WithTop NNReal) < l →
      ∃ k : Nat, a ≤ v k ∧ (v k : WithTop NNReal) < l) :
    ∃ r : Nat → WithTop NNReal → NNReal,
      (∀ n, Measurable (r n)) ∧ (∀ n, (Set.range (r n)).Finite) ∧
      (∀ l, Monotone (fun n => r n l)) ∧
      (∀ n l, 0 < l → (r n l : WithTop NNReal) < l) ∧
      (∀ a : NNReal, ∀ l : WithTop NNReal, (a : WithTop NNReal) < l → ∃ n, a ≤ r n l) := by sorry
