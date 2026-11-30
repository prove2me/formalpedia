-- Prove2me | Theorems.hex_79.hex_bf.Thm_Scott1980_Neighborhood_splitVLeft_congr
-- name    : Scott1980.Neighborhood.splitVLeft_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:36:24.221379+00:00
-- url     : https://prove2.me/theorems/79bf43a3-0d07-561e-9089-03732d56658b
-- title:
--   Neighborhood: split VLeft congr
-- statement:
--   **`ComputableBisection.left_congr` for `splitVLeft`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L503-L505
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L503-L505

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.splitVLeft_congr {n n' : ℕ} (hn : VX n = VX n') :
    VX (splitVLeft n) = VX (splitVLeft n') := by sorry
