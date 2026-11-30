-- Prove2me | Theorems.hex_c6.hex_3e.Thm_Scott1980_Neighborhood_primrec_datomDec
-- name    : Scott1980.Neighborhood.primrec_datomDec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:59:00.710522+00:00
-- url     : https://prove2.me/theorems/c63e1bdf-a090-51e9-94d2-5ac239e0bb40
-- title:
--   Neighborhood: primrec datom Dec
-- statement:
--   The Neighborhood construction uses the primrec datom Dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L275-L276
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L275-L276

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.primrec_datomDec : Nat.Primrec (datomDec P) := by sorry
