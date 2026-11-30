-- Prove2me | Theorems.hex_b9.hex_ae.Thm_Scott1980_Neighborhood_idxSet_masterIdx_eq_univ
-- name    : Scott1980.Neighborhood.idxSet_masterIdx_eq_univ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:13:44.397521+00:00
-- url     : https://prove2.me/theorems/b9ae9bed-5df4-40b9-869b-3e15dd80fb24
-- title:
--   Neighborhood: idx Set master Idx eq univ
-- statement:
--   `idxSet P.X P.masterIdx = Set.univ`: `masterIdx` indexes `D`'s master `Δ`, and every
--   `D`-neighbourhood is `⊆ Δ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/DAtomDecidable.lean#L96-L100
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/DAtomDecidable.lean#L96-L100

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_da.hex_40.Def_Scott1980_Neighborhood_DAtomDecidable
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.idxSet_masterIdx_eq_univ : idxSet P.X P.masterIdx = Set.univ := by sorry
