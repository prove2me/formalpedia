-- Prove2me | Theorems.hex_cf.hex_83.Thm_Scott1980_Neighborhood_Exercise515_sunion_mul
-- name    : Scott1980.Neighborhood.Exercise515.sunion_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:41:51.481339+00:00
-- url     : https://prove2.me/theorems/cf833c02-42c8-4b29-bb09-0e7d93183db3
-- title:
--   Exercise515: sunion mul
-- statement:
--   Right distributivity `(a ∪ b)·c = a·c ∪ b·c` (choice-free).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise515.lean#L60-L68
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise515.lean#L60-L68

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Definitions.hex_37.hex_4d.Def_Scott1980_Neighborhood_Exercise515
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise515
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]

theorem Scott1980.Neighborhood.Exercise515.sunion_mul (a b c : Set S) : (a ∪ b) * c = a * c ∪ b * c := by sorry
