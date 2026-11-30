-- Prove2me | Theorems.hex_60.hex_92.Thm_Scott1980_Neighborhood_deltaOf_two_pow_add_self
-- name    : Scott1980.Neighborhood.deltaOf_two_pow_add_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:57:49.890606+00:00
-- url     : https://prove2.me/theorems/60926008-192d-41f1-a313-59c9868e0125
-- title:
--   Neighborhood: delta Of two pow add self
-- statement:
--   Adding `2ⁿ` to an `m < 2ⁿ` sets exactly bit `n` (no carry beyond it).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L701-L703
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L701-L703

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.deltaOf_two_pow_add_self {n m : ℕ} (hm : m < 2 ^ n) : deltaOf (m + 2 ^ n) n = true := by sorry
