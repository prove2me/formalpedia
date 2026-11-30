-- Prove2me | Theorems.hex_c3.hex_f4.Thm_Scott1980_Neighborhood_myFirstBit_le
-- name    : Scott1980.Neighborhood.myFirstBit_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:18:52.432685+00:00
-- url     : https://prove2.me/theorems/c3f490a1-fbf0-4827-9ad8-22a9f5a4a7eb
-- title:
--   Neighborhood: my First Bit le
-- statement:
--   **`myFirstBit` never overshoots its bound.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L117-L118
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L117-L118

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.myFirstBit_le (m N : ℕ) : myFirstBit m N ≤ N := by sorry
