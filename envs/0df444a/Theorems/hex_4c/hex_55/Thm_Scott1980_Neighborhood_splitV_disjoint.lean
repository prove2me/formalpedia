-- Prove2me | Theorems.hex_4c.hex_55.Thm_Scott1980_Neighborhood_splitV_disjoint
-- name    : Scott1980.Neighborhood.splitV_disjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:35:41.837999+00:00
-- url     : https://prove2.me/theorems/4c5516c0-2e54-567f-837d-64bdf4476e2f
-- title:
--   Neighborhood: split V disjoint
-- statement:
--   **Exercise 8.12(e)(b), disjointness**: `splitVLeft`/`splitVRight` cover disjoint pieces —
--   transcribes `V_no_minimal`'s `hInter` verbatim.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L438-L449
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L438-L449

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.splitV_disjoint (n : ℕ) : VX (splitVLeft n) ∩ VX (splitVRight n) = ∅ := by sorry
