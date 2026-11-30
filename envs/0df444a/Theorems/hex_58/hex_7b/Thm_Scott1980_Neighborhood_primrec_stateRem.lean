-- Prove2me | Theorems.hex_58.hex_7b.Thm_Scott1980_Neighborhood_primrec_stateRem
-- name    : Scott1980.Neighborhood.primrec_stateRem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:04:34.409221+00:00
-- url     : https://prove2.me/theorems/587bc4aa-dc7a-5d33-844d-cff4a51a72e5
-- title:
--   Neighborhood: primrec state Rem
-- statement:
--   The Neighborhood construction uses the primrec state Rem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L166-L166
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L166-L166

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {E : NeighborhoodSystem α} (Q : ComputablePresentation E)

theorem Scott1980.Neighborhood.primrec_stateRem : Nat.Primrec stateRem := by sorry
