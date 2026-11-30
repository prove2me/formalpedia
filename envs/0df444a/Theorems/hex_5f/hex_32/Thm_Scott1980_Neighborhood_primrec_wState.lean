-- Prove2me | Theorems.hex_5f.hex_32.Thm_Scott1980_Neighborhood_primrec_wState
-- name    : Scott1980.Neighborhood.primrec_wState
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:04:33.657477+00:00
-- url     : https://prove2.me/theorems/5f324f4c-96de-5347-889d-633e50b427e6
-- title:
--   Neighborhood: primrec w State
-- statement:
--   The Neighborhood construction uses the primrec w State property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L165-L165
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L165-L165

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {E : NeighborhoodSystem α} (Q : ComputablePresentation E)

theorem Scott1980.Neighborhood.primrec_wState : Nat.Primrec wState := by sorry
