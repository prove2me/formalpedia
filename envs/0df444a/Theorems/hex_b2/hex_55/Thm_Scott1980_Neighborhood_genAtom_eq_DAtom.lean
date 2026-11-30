-- Prove2me | Theorems.hex_b2.hex_55.Thm_Scott1980_Neighborhood_genAtom_eq_DAtom
-- name    : Scott1980.Neighborhood.genAtom_eq_DAtom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:04:13.269136+00:00
-- url     : https://prove2.me/theorems/b255968a-fa2e-5c1b-b4e7-4532c9303e22
-- title:
--   Neighborhood: gen Atom eq DAtom
-- statement:
--   **`genAtom` reindexed via `idxSet e` matches `DAtom (P0 P)` at the `posnegList`
--   accumulator.** The heart of Part 6c: since `(P0 P).X = e P`, this is exactly the fact that a
--   `D`-side atom (Boolean-sequence style) and its `(pos, neg)`-list-style description agree.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88b.lean#L156-L193
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88b.lean#L156-L193

import Definitions.hex_da.hex_40.Def_Scott1980_Neighborhood_DAtomDecidable
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.genAtom_eq_DAtom (δ : ℕ → Bool) :
    ∀ n, genAtom (idxSet (e P)) Set.univ δ n =
      DAtom (P0 P) (posnegList δ n).1 (posnegList δ n).2 := by sorry
