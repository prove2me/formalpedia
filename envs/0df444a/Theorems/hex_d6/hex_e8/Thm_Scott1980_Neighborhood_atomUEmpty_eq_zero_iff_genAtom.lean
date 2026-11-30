-- Prove2me | Theorems.hex_d6.hex_e8.Thm_Scott1980_Neighborhood_atomUEmpty_eq_zero_iff_genAtom
-- name    : Scott1980.Neighborhood.atomUEmpty_eq_zero_iff_genAtom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:57:17.8006+00:00
-- url     : https://prove2.me/theorems/d6e8f012-b737-5ec7-91dd-9f4c0e46cf4e
-- title:
--   Neighborhood: atom UEmpty eq zero iff gen Atom
-- statement:
--   The Neighborhood construction uses the atom UEmpty eq zero iff gen Atom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L450-L456
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L450-L456

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.atomUEmpty_eq_zero_iff_genAtom (n k : ℕ) :
    atomUEmpty P n k = 0 ↔ genAtom (idxSet (e P)) Set.univ (deltaOf k) n ≠ ∅ := by sorry
