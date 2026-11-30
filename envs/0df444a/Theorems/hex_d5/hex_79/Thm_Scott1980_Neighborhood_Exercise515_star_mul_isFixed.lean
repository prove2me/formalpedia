-- Prove2me | Theorems.hex_d5.hex_79.Thm_Scott1980_Neighborhood_Exercise515_star_mul_isFixed
-- name    : Scott1980.Neighborhood.Exercise515.star_mul_isFixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:42:51.589536+00:00
-- url     : https://prove2.me/theorems/d579b60f-c430-53e1-a51a-cf6e2b2de090
-- title:
--   Exercise515: star mul is Fixed
-- statement:
--   `z*·v` is a fixed point of `w ↦ z·w ∪ v`: the star identity `z·(z*·v) ∪ v = z*·v`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise515.lean#L122-L125
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise515.lean#L122-L125

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Definitions.hex_37.hex_4d.Def_Scott1980_Neighborhood_Exercise515
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise515
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]

theorem Scott1980.Neighborhood.Exercise515.star_mul_isFixed (z v : Set S) : z * (star z * v) ∪ v = star z * v := by sorry
