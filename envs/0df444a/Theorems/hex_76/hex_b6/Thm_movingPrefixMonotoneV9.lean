-- Prove2me | Theorems.hex_76.hex_b6.Thm_movingPrefixMonotoneV9
-- name    : movingPrefixMonotoneV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:59:33.032147+00:00
-- url     : https://prove2.me/theorems/76b62b21-907c-54a4-8a82-7444c21bd81a
-- title:
--   Increasing prefix count approximations
-- statement:
--   An increasing family of cutoffs gives increasing prefix evaluations.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem movingPrefixMonotoneV9
    {W E : Type} [MeasurableSpace W] [MeasurableSpace E]
    (L : W → WithTop NNReal) (N : W → Measure (NNReal × E))
    (r : Nat → WithTop NNReal → NNReal) (hMon : ∀ l, Monotone (fun n => r n l)) :
    ∀ w A, MeasurableSet A → Monotone (fun n => (N w).restrict {a | a.1 ≤ r n (L w)} A) := by sorry
