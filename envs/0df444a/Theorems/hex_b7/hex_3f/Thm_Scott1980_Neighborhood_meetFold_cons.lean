-- Prove2me | Theorems.hex_b7.hex_3f.Thm_Scott1980_Neighborhood_meetFold_cons
-- name    : Scott1980.Neighborhood.meetFold_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:44:43.417943+00:00
-- url     : https://prove2.me/theorems/b73f83f7-527d-45c9-be66-8161b4b4bd6d
-- title:
--   Neighborhood: meet Fold cons
-- statement:
--   The Neighborhood construction uses the meet Fold cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/DAtomDecidable.lean#L133-L136
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/DAtomDecidable.lean#L133-L136

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_da.hex_40.Def_Scott1980_Neighborhood_DAtomDecidable
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable (cons : ℕ → ℕ)

theorem Scott1980.Neighborhood.meetFold_cons (i : ℕ) (rest : List ℕ) :
    meetFold P cons (i :: rest) = (rest.foldl (meetStep P cons) (meetStep P cons
      (Nat.pair 1 P.masterIdx) i)) := by sorry
