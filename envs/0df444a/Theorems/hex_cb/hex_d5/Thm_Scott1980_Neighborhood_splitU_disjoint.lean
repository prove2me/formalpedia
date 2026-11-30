-- Prove2me | Theorems.hex_cb.hex_d5.Thm_Scott1980_Neighborhood_splitU_disjoint
-- name    : Scott1980.Neighborhood.splitU_disjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:52:49.996495+00:00
-- url     : https://prove2.me/theorems/cbd5eb29-217d-56c8-9b55-7d51654ad151
-- title:
--   Neighborhood: split U disjoint
-- statement:
--   **Theorem 8.8(b) Part 4, disjointness**: `splitULeft`/`splitURight` cover disjoint pieces.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L283-L288
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L283-L288

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.splitU_disjoint (n : ℕ) : UX (splitULeft n) ∩ UX (splitURight n) = ∅ := by sorry
