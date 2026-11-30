-- Prove2me | Theorems.hex_96.hex_24.Thm_Scott1980_Neighborhood_yFold_two_pow_found
-- name    : Scott1980.Neighborhood.yFold_two_pow_found
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:05:41.761215+00:00
-- url     : https://prove2.me/theorems/96247edc-167c-55e7-8721-f7a511827239
-- title:
--   Neighborhood: y Fold two pow found
-- statement:
--   The Neighborhood construction uses the y Fold two pow found property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L963-L964
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L963-L964

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.yFold_two_pow_found (n : ℕ) : (yFold P n (2 ^ n)).unpair.1 = 1 := by sorry
