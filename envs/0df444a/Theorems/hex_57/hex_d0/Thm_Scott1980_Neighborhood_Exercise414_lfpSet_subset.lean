-- Prove2me | Theorems.hex_57.hex_d0.Thm_Scott1980_Neighborhood_Exercise414_lfpSet_subset
-- name    : Scott1980.Neighborhood.Exercise414.lfpSet_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:22:17.363501+00:00
-- url     : https://prove2.me/theorems/57d03ccb-bc95-5071-a025-399633ef2572
-- title:
--   Exercise414: lfp Set subset
-- statement:
--   `lfpSet f ⊆ x` for every pre-fixed point `f(x) ⊆ x`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise414.lean#L74-L75
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise414.lean#L74-L75

import Mathlib.Data.Set.Basic
import Mathlib.Order.Monotone.Basic
import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise414
variable {A : Type*}

theorem Scott1980.Neighborhood.Exercise414.lfpSet_subset (f : Set A → Set A) {x : Set A} (hx : f x ⊆ x) : lfpSet f ⊆ x := by sorry
