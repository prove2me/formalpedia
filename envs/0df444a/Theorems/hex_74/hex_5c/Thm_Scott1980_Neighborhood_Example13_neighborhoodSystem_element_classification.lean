-- Prove2me | Theorems.hex_74.hex_5c.Thm_Scott1980_Neighborhood_Example13_neighborhoodSystem_element_classification
-- name    : Scott1980.Neighborhood.Example13.neighborhoodSystem.element_classification
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:01:55.313358+00:00
-- url     : https://prove2.me/theorems/745cff49-e62b-53b7-bf4d-750200062932
-- title:
--   neighborhood System: element classification
-- statement:
--   Every element of Example 1.3 is one of the three filters in the linear chain.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example13.lean#L262-L279
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example13.lean#L262-L279

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_ef.hex_f2.Def_Scott1980_Neighborhood_Example13
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example13
open Scott1980.Neighborhood.Example13.neighborhoodSystem
open NeighborhoodSystem

theorem Scott1980.Neighborhood.Example13.neighborhoodSystem.element_classification (x : neighborhoodSystem.Element) :
    x = bot ∨ x = elemTwelve ∨ x = elemTwo := by sorry
