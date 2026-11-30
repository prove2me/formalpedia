-- Prove2me | Theorems.hex_bb.hex_23.Thm_Scott1980_Neighborhood_IPos_cons
-- name    : Scott1980.Neighborhood.IPos_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:57:34.0426+00:00
-- url     : https://prove2.me/theorems/bb23cbd3-a291-5efb-bd54-d77e32c15185
-- title:
--   Neighborhood: IPos cons
-- statement:
--   The Neighborhood construction uses the IPos cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/DAtomDecidable.lean#L75-L83
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/DAtomDecidable.lean#L75-L83

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_da.hex_40.Def_Scott1980_Neighborhood_DAtomDecidable
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.IPos_cons (i : ℕ) (rest : List ℕ) :
    IPos P (i :: rest) = idxSet P.X i ∩ IPos P rest := by sorry
