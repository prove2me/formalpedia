-- Prove2me | Theorems.hex_b5.hex_4e.Thm_Scott1980_Neighborhood_Example12_neighborhoodSystem_bot_lt_elemZero
-- name    : Scott1980.Neighborhood.Example12.neighborhoodSystem.bot_lt_elemZero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:01:26.010033+00:00
-- url     : https://prove2.me/theorems/b54e1255-8e96-542d-aa8c-8cd85685d664
-- title:
--   neighborhood System: bot lt elem Zero
-- statement:
--   The bottom filter is the only partial element: it is strictly below both total elements.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example12.lean#L270-L276
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example12.lean#L270-L276

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_ee.hex_59.Def_Scott1980_Neighborhood_Example12
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example12
open Scott1980.Neighborhood.Example12.neighborhoodSystem
open NeighborhoodSystem

theorem Scott1980.Neighborhood.Example12.neighborhoodSystem.bot_lt_elemZero : bot < elemZero := by sorry
