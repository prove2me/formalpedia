-- Prove2me | Theorems.hex_84.hex_29.Thm_Scott1980_Neighborhood_Exercise515_mem_star_singleton
-- name    : Scott1980.Neighborhood.Exercise515.mem_star_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:46.059433+00:00
-- url     : https://prove2.me/theorems/84294d8e-e994-5d36-9079-2f1a068dbe81
-- title:
--   Exercise515: mem star singleton
-- statement:
--   `{e}* = e* = {Λ, e, e², …}`: a point lies in `star {e}` iff it is some power of `e`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise515.lean#L175-L179
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise515.lean#L175-L179

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Definitions.hex_37.hex_4d.Def_Scott1980_Neighborhood_Exercise515
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise515
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]

theorem Scott1980.Neighborhood.Exercise515.mem_star_singleton (e s : S) : s ∈ star ({e} : Set S) ↔ ∃ n, s = e ^ n := by sorry
