-- Prove2me | Theorems.hex_c9.hex_67.Thm_Scott1980_Neighborhood_primrec_YseqCode
-- name    : Scott1980.Neighborhood.primrec_YseqCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:01:30.854712+00:00
-- url     : https://prove2.me/theorems/c96798ed-d80d-5e5d-ae16-fbd4ab639020
-- title:
--   Neighborhood: primrec Yseq Code
-- statement:
--   The Neighborhood construction uses the primrec Yseq Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L971-L977
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L971-L977

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.primrec_YseqCode : Nat.Primrec (YseqCode P) := by sorry
