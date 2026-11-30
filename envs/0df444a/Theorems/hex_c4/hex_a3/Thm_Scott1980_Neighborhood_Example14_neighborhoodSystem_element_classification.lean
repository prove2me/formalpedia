-- Prove2me | Theorems.hex_c4.hex_a3.Thm_Scott1980_Neighborhood_Example14_neighborhoodSystem_element_classification
-- name    : Scott1980.Neighborhood.Example14.neighborhoodSystem.element_classification
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:10.511899+00:00
-- url     : https://prove2.me/theorems/c4a325ff-8708-523c-a5cb-50ab3861b043
-- title:
--   neighborhood System: element classification
-- statement:
--   **Example 1.4 classification.** Every filter is one of the seven: the bottom `⊥`, the two
--   branch partials `elemZero`/`elemOne`, or one of the four total leaf elements.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example14.lean#L761-L790
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example14.lean#L761-L790

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_29.hex_6e.Def_Scott1980_Neighborhood_Example14
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example14
open Scott1980.Neighborhood.Example14.neighborhoodSystem
open NeighborhoodSystem

theorem Scott1980.Neighborhood.Example14.neighborhoodSystem.element_classification (x : neighborhoodSystem.Element) :
    x = bot ∨ x = elemZero ∨ x = elemOne ∨ x = elem00 ∨ x = elem01 ∨ x = elem10 ∨ x = elem11 := by sorry
