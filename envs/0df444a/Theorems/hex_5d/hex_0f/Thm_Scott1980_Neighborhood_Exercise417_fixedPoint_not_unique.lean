-- Prove2me | Theorems.hex_5d.hex_0f.Thm_Scott1980_Neighborhood_Exercise417_fixedPoint_not_unique
-- name    : Scott1980.Neighborhood.Exercise417.fixedPoint_not_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:08.734769+00:00
-- url     : https://prove2.me/theorems/5d0fcddd-c315-4df1-862c-69f1e78e2c1a
-- title:
--   Exercise417: fixed Point not unique
-- statement:
--   **Exercise 4.17 (Scott 1981, PRG-19).** The fixed point need **not** be unique: over `S = ℕ`
--   (under `·`) with `a = b = 1`, both `{1}` (the least solution) and `Set.univ` solve the equation, and
--   they are distinct.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise417.lean#L133-L138
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise417.lean#L133-L138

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

theorem Scott1980.Neighborhood.Exercise417.fixedPoint_not_unique :
    ∃ x y : Set ℕ, F 1 1 x = x ∧ F 1 1 y = y ∧ x ≠ y := by sorry
