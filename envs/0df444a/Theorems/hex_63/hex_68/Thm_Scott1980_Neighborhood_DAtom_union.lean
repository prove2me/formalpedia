-- Prove2me | Theorems.hex_63.hex_68.Thm_Scott1980_Neighborhood_DAtom_union
-- name    : Scott1980.Neighborhood.DAtom_union
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:06:34.273498+00:00
-- url     : https://prove2.me/theorems/636870e1-d0f0-4085-a5fe-47cbb436b7b0
-- title:
--   Neighborhood: DAtom union
-- statement:
--   **The `D`-side atom splits along any prepended index** (Scott's `Δ = idxSetₙ ∪ (Δ∖idxSetₙ)`,
--   pulled back through `DAtom`): needed to show that once the "negative refinement" of a nonempty atom
--   is empty, the atom already coincides with its own "positive refinement" outright.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L1189-L1193
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L1189-L1193

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.DAtom_union (i : ℕ) (pos neg : List ℕ) :
    DAtom (P0 P) pos neg = DAtom (P0 P) (i :: pos) neg ∪ DAtom (P0 P) pos (i :: neg) := by sorry
