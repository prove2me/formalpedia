-- Prove2me | Theorems.hex_9b.hex_aa.Thm_Scott1980_Neighborhood_Example15_mem_iff_nonempty
-- name    : Scott1980.Neighborhood.Example15.mem_iff_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:34.342571+00:00
-- url     : https://prove2.me/theorems/9baaa5e8-4760-5cd6-87d9-ab774c684d39
-- title:
--   Example15: mem iff nonempty
-- statement:
--   The neighbourhoods of Example 1.5 are exactly the non-empty subsets.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example15.lean#L75-L75
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example15.lean#L75-L75

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic
import Definitions.hex_72.hex_82.Def_Scott1980_Neighborhood_Example15
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example15
open NeighborhoodSystem

theorem Scott1980.Neighborhood.Example15.mem_iff_nonempty (X : Set Token) : neighborhoodSystem.mem X ↔ X.Nonempty := by sorry
