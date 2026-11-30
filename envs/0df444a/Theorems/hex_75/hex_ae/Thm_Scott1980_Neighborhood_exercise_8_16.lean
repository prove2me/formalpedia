-- Prove2me | Theorems.hex_75.hex_ae.Thm_Scott1980_Neighborhood_exercise_8_16
-- name    : Scott1980.Neighborhood.exercise_8_16
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:25:43.676993+00:00
-- url     : https://prove2.me/theorems/75ae7e73-ca99-457c-8647-454eeadd1bf0
-- title:
--   Neighborhood: exercise 8 16
-- statement:
--   **Exercise 8.16 (Scott 1981, PRG-19), in full.**
--
--   Part 1: for finitary projections `a, b : E → E`, `a ≤ b ↔ D_a ◁ D_b` (fills the gap at the end of
--   Theorem 8.6's proof).
--
--   Part 2: if `a : E → E` is computable relative to a `ComputablePresentation P` of `E` — i.e. `E` is
--   effectively given (via `P`) and `a` is computable (relative to `P`) — then `D_a` is effectively
--   given (finishes off Theorem 8.8's proof). This is `Theorem88m.lean`'s `fixedNbhd_isEffectivelyGiven`,
--   cited here under the exercise's name.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise816.lean#L82-L88
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise816.lean#L82-L88

import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_74.hex_44.Def_Scott1980_Neighborhood_Theorem88m
import Definitions.hex_51.hex_9e.Def_Scott1980_Neighborhood_Exercise816
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.exercise_8_16 :
    (∀ {a b : ApproximableMap E E}, IsFinitaryProjection a → IsFinitaryProjection b →
        (a ≤ b ↔ fixedNbhd a ◁ fixedNbhd b)) ∧
      (∀ {P : ComputablePresentation E} {a : ApproximableMap E E},
        IsComputableMap P P a → (fixedNbhd a).IsEffectivelyGiven) := by sorry
