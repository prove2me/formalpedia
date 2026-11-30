-- Prove2me | Theorems.hex_ca.hex_40.Thm_Scott1980_Neighborhood_minLevel_min
-- name    : Scott1980.Neighborhood.minLevel_min
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:27:46.806811+00:00
-- url     : https://prove2.me/theorems/ca40378f-0781-5ce4-a18c-f3c27b7bb52d
-- title:
--   Neighborhood: min Level min
-- statement:
--   **`minLevel k m` is minimal**: no smaller `j` witnesses presentability.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean#L241-L247
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean#L241-L247

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.minLevel_min {k m j : ℕ} (hj : j < minLevel k m) : isPeriodicMask k j m ≠ 1 := by sorry
