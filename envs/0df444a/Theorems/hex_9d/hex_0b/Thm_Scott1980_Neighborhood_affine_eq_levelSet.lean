-- Prove2me | Theorems.hex_9d.hex_0b.Thm_Scott1980_Neighborhood_affine_eq_levelSet
-- name    : Scott1980.Neighborhood.affine_eq_levelSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:04:15.545144+00:00
-- url     : https://prove2.me/theorems/9d0bbc90-5cb9-4bd8-84f5-f8ba7c68316b
-- title:
--   Neighborhood: affine eq level Set
-- statement:
--   `affine k ℓ` itself is the singleton-bitmask `levelSet`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812.lean#L150-L152
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812.lean#L150-L152

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Combinatorics.Colex
import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

theorem Scott1980.Neighborhood.affine_eq_levelSet (k ℓ : ℕ) : affine k ℓ = levelSet k (2 ^ ℓ) := by sorry
