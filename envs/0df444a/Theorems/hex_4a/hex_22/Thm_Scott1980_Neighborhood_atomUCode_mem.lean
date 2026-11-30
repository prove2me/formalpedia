-- Prove2me | Theorems.hex_4a.hex_22.Thm_Scott1980_Neighborhood_atomUCode_mem
-- name    : Scott1980.Neighborhood.atomUCode_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:13:18.572099+00:00
-- url     : https://prove2.me/theorems/4a22c4d5-6dc2-46cf-b9da-e48e63420ac7
-- title:
--   Neighborhood: atom UCode mem
-- statement:
--   **Validity**, the free half of the invariant: `UX` never needs an emptiness hypothesis at all.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L542-L542
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L542-L542

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.atomUCode_mem (n k : ℕ) : U.mem (UX (atomUCode P n k)) := by sorry
