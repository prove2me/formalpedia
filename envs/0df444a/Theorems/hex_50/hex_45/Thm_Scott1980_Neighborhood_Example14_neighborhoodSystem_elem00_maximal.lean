-- Prove2me | Theorems.hex_50.hex_45.Thm_Scott1980_Neighborhood_Example14_neighborhoodSystem_elem00_maximal
-- name    : Scott1980.Neighborhood.Example14.neighborhoodSystem.elem00_maximal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:36:52.153353+00:00
-- url     : https://prove2.me/theorems/504530df-b95a-5773-bbaa-bf929e3ec9a4
-- title:
--   neighborhood System: elem00 maximal
-- statement:
--   The neighborhood System construction uses the elem00 maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example14.lean#L850-L851
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example14.lean#L850-L851

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_29.hex_6e.Def_Scott1980_Neighborhood_Example14
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example14
open Scott1980.Neighborhood.Example14.neighborhoodSystem
open NeighborhoodSystem

theorem Scott1980.Neighborhood.Example14.neighborhoodSystem.elem00_maximal (x : neighborhoodSystem.Element) (h : elem00 ≤ x) : x = elem00 := by sorry
