-- Prove2me | Theorems.hex_7b.hex_4b.Thm_Scott1980_Neighborhood_isOpen_genPoint
-- name    : Scott1980.Neighborhood.isOpen_genPoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:24:42.626969+00:00
-- url     : https://prove2.me/theorems/7b4bdaec-333c-5a4b-92dc-119a73c5310f
-- title:
--   Neighborhood: is Open gen Point
-- statement:
--   The Neighborhood construction uses the is Open gen Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813c.lean#L74-L74
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813c.lean#L74-L74

import Definitions.hex_b6.hex_c6.Def_Scott1980_Neighborhood_Exercise813b
import Mathlib.Topology.Constructions
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Clopen
import Definitions.hex_c2.hex_c6.Def_Scott1980_Neighborhood_Exercise813c
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood

theorem Scott1980.Neighborhood.isOpen_genPoint (i : ℕ) : IsOpen (genPoint i) := by sorry
