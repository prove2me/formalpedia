-- Prove2me | Theorems.hex_63.hex_da.Thm_Scott1980_Neighborhood_Exercise414_lfpSet_least
-- name    : Scott1980.Neighborhood.Exercise414.lfpSet_least
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:23:25.404767+00:00
-- url     : https://prove2.me/theorems/63da6cbc-9d66-533c-aab9-fc1f226b380d
-- title:
--   Exercise414: lfp Set least
-- statement:
--   **Exercise 4.13(2) (Scott 1981, PRG-19).** `lfpSet f` is the *least* fixed point: any fixed
--   point `y = f(y)` satisfies `b ⊆ y`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise414.lean#L92-L93
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise414.lean#L92-L93

import Mathlib.Data.Set.Basic
import Mathlib.Order.Monotone.Basic
import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise414
variable {A : Type*}

theorem Scott1980.Neighborhood.Exercise414.lfpSet_least (f : Set A → Set A) {y : Set A} (hy : f y = y) :
    lfpSet f ⊆ y := by sorry
