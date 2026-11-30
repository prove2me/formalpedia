-- Prove2me | Theorems.hex_ab.hex_45.Thm_Scott1980_Neighborhood_deltaOf_mod_two_pow_of_lt
-- name    : Scott1980.Neighborhood.deltaOf_mod_two_pow_of_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:56:02.563613+00:00
-- url     : https://prove2.me/theorems/ab4569d5-a6a8-5739-8bbf-0704f64380c0
-- title:
--   Neighborhood: delta Of mod two pow of lt
-- statement:
--   Reducing modulo `2ⁿ` never disturbs bits strictly below `n`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L706-L709
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L706-L709

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.deltaOf_mod_two_pow_of_lt {k n i : ℕ} (hi : i < n) :
    deltaOf (k % 2 ^ n) i = deltaOf k i := by sorry
