-- Prove2me | Theorems.hex_c1.hex_8c.Thm_Scott1980_Neighborhood_Exercise421_mulOp_lfp_eq_multiples
-- name    : Scott1980.Neighborhood.Exercise421.mulOp_lfp_eq_multiples
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:33.519271+00:00
-- url     : https://prove2.me/theorems/c18cf925-c7db-4db7-89a8-cd42f995824e
-- title:
--   Exercise421: mul Op lfp eq multiples
-- statement:
--   **Exercise 4.21 (Scott 1981, PRG-19).** The least solution of the multiplication equation
--   `n·ℕ = {0} ∪ {n + m ∣ m ∈ n·ℕ}` is exactly the set of **multiples of `n`**.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise421.lean#L175-L193
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise421.lean#L175-L193

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Tactic
import Definitions.hex_08.hex_76.Def_Scott1980_Neighborhood_Exercise421
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise421
open Scott1980.Neighborhood.Exercise414

theorem Scott1980.Neighborhood.Exercise421.mulOp_lfp_eq_multiples (n : ℕ) :
    lfpSet (mulOp n) = {k | ∃ i, k = n * i} := by sorry
