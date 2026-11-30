-- Prove2me | Theorems.hex_d4.hex_db.Thm_Scott1980_Neighborhood_levelSet_splitVMin
-- name    : Scott1980.Neighborhood.levelSet_splitVMin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:22:16.316391+00:00
-- url     : https://prove2.me/theorems/d4db4563-8099-5449-be40-0133f298ab09
-- title:
--   Neighborhood: level Set split VMin
-- statement:
--   `(splitVMinLevel n, splitVMinMask n)` presents the same set as `canonIdx n`'s own pair, i.e.
--   `VX n` itself.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L241-L242
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L241-L242

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.levelSet_splitVMin (n : ℕ) : levelSet (splitVMinLevel n) (splitVMinMask n) = VX n := by sorry
