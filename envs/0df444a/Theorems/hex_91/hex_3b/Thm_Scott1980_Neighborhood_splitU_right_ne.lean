-- Prove2me | Theorems.hex_91.hex_3b.Thm_Scott1980_Neighborhood_splitU_right_ne
-- name    : Scott1980.Neighborhood.splitU_right_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:10:18.264271+00:00
-- url     : https://prove2.me/theorems/913b1320-8d26-5ddb-ac31-c2fdd401ba15
-- title:
--   Neighborhood: split U right ne
-- statement:
--   **Theorem 8.8(b) Part 4, properness (right)**: `splitURight n` is a *proper* subset of `Xₙ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L312-L318
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L312-L318

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.splitU_right_ne (n : ℕ) : UX (splitURight n) ≠ UX n := by sorry
