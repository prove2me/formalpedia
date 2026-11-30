-- Prove2me | Theorems.hex_51.hex_a3.Thm_Scott1980_Neighborhood_Exercise414_gfpSet_subset_f
-- name    : Scott1980.Neighborhood.Exercise414.gfpSet_subset_f
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:23:24.269126+00:00
-- url     : https://prove2.me/theorems/51a319ec-922c-5173-a30e-c1c5982b470b
-- title:
--   Exercise414: gfp Set subset f
-- statement:
--   `gfpSet f ⊆ f (gfpSet f)`: it is a post-fixed point.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise414.lean#L50-L53
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise414.lean#L50-L53

import Mathlib.Data.Set.Basic
import Mathlib.Order.Monotone.Basic
import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise414
variable {A : Type*}

theorem Scott1980.Neighborhood.Exercise414.gfpSet_subset_f (f : Set A → Set A) (hf : Monotone f) :
    gfpSet f ⊆ f (gfpSet f) := by sorry
