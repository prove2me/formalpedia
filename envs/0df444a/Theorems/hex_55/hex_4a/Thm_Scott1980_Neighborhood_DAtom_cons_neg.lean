-- Prove2me | Theorems.hex_55.hex_4a.Thm_Scott1980_Neighborhood_DAtom_cons_neg
-- name    : Scott1980.Neighborhood.DAtom_cons_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:56:52.982515+00:00
-- url     : https://prove2.me/theorems/554a3bdd-2668-54c6-839c-89c01e1fdf7e
-- title:
--   Neighborhood: DAtom cons neg
-- statement:
--   `DAtom` gains a negative constraint by intersecting with the complement of `idxSet`, prepended.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L335-L344
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L335-L344

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.DAtom_cons_neg (Q : ComputablePresentation D) (j : ℕ) (pos neg : List ℕ) :
    DAtom Q pos (j :: neg) = (Set.univ \ idxSet Q.X j) ∩ DAtom Q pos neg := by sorry
