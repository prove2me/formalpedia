-- Prove2me | Theorems.hex_c6.hex_aa.Thm_Scott1980_Neighborhood_Exercise421_mem_fixedPoint_iff
-- name    : Scott1980.Neighborhood.Exercise421.mem_fixedPoint_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:27:59.518618+00:00
-- url     : https://prove2.me/theorems/c6aaeb4b-7a69-522c-9318-76e365904f3d
-- title:
--   Exercise421: mem fixed Point iff
-- statement:
--   The key step toward uniqueness: any fixed point `u` of `leOp` agrees with `≤` pointwise.
--   By induction on the second coordinate `m`; the base case `m = 0` uses that the successor clause
--   cannot produce a `0` on the right.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise421.lean#L78-L100
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise421.lean#L78-L100

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Tactic
import Definitions.hex_08.hex_76.Def_Scott1980_Neighborhood_Exercise421
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise421
open Scott1980.Neighborhood.Exercise414

theorem Scott1980.Neighborhood.Exercise421.mem_fixedPoint_iff {u : Set (ℕ × ℕ)} (hu : leOp u = u) (n m : ℕ) :
    (n, m) ∈ u ↔ n ≤ m := by sorry
