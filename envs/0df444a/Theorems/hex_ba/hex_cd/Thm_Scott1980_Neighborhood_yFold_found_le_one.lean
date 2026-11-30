-- Prove2me | Theorems.hex_ba.hex_cd.Thm_Scott1980_Neighborhood_yFold_found_le_one
-- name    : Scott1980.Neighborhood.yFold_found_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:01:01.56676+00:00
-- url     : https://prove2.me/theorems/bacd86a1-adaa-5fd4-8e43-70575e47c338
-- title:
--   Neighborhood: y Fold found le one
-- statement:
--   The Neighborhood construction uses the y Fold found le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L878-L889
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L878-L889

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.yFold_found_le_one (n : ℕ) : ∀ N, (yFold P n N).unpair.1 ≤ 1 := by sorry
