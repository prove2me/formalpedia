-- Prove2me | Theorems.hex_a4.hex_71.Thm_Scott1980_Neighborhood_Exercise417_leastSolution_eq
-- name    : Scott1980.Neighborhood.Exercise417.leastSolution_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:25:14.094188+00:00
-- url     : https://prove2.me/theorems/a4715bbb-ce07-40c0-ae2b-9fd9bd0ae708
-- title:
--   Exercise417: least Solution eq
-- statement:
--   The least solution `lfpSet (F a b)` indeed solves Scott's equation `x = {1} ∪ {a, b} ∪ x · x`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise417.lean#L73-L75
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise417.lean#L73-L75

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Definitions.hex_85.hex_e6.Def_Scott1980_Neighborhood_Exercise417
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise417
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]

theorem Scott1980.Neighborhood.Exercise417.leastSolution_eq (a b : S) :
    F a b (lfpSet (F a b)) = lfpSet (F a b) := by sorry
