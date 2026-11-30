-- Prove2me | Theorems.hex_b8.hex_a4.Thm_Scott1980_Neighborhood_atomUEmpty_eq_one_iff
-- name    : Scott1980.Neighborhood.atomUEmpty_eq_one_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:57:08.244055+00:00
-- url     : https://prove2.me/theorems/b8a4aeee-73ca-5978-9682-3a4904d949d1
-- title:
--   Neighborhood: atom UEmpty eq one iff
-- statement:
--   The Neighborhood construction uses the atom UEmpty eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L441-L443
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L441-L443

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.atomUEmpty_eq_one_iff (n k : ℕ) :
    atomUEmpty P n k = 1 ↔ DAtom (P0 P) (decodeList (atomUPos P n k)) (decodeList (atomUNeg P n k)) = ∅ := by sorry
