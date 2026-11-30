-- Prove2me | Theorems.hex_cc.hex_b2.Thm_Scott1980_Neighborhood_Exercise515_arden
-- name    : Scott1980.Neighborhood.Exercise515.arden
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:56:20.362061+00:00
-- url     : https://prove2.me/theorems/ccb21454-97f4-5b9b-828b-42da751d54d6
-- title:
--   Exercise515: arden
-- statement:
--   **Arden's lemma.** The least solution of `w = z·w ∪ v` in `P S` is `z*·v`. (Stated via
--   `lfpSet`, Exercise 4.14; the proof uses neither `Monotone` nor `⋃` order lemmas, so it is
--   choice-free.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise515.lean#L153-L157
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise515.lean#L153-L157

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Definitions.hex_37.hex_4d.Def_Scott1980_Neighborhood_Exercise515
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise515
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]

theorem Scott1980.Neighborhood.Exercise515.arden (z v : Set S) : lfpSet (G z v) = star z * v := by sorry
