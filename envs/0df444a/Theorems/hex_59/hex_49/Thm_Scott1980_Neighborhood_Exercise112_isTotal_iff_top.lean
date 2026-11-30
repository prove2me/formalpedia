-- Prove2me | Theorems.hex_59.hex_49.Thm_Scott1980_Neighborhood_Exercise112_isTotal_iff_top
-- name    : Scott1980.Neighborhood.Exercise112.isTotal_iff_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:46.050878+00:00
-- url     : https://prove2.me/theorems/5949e240-fb91-5abc-9e5d-8b4599b0a08a
-- title:
--   Exercise112: is Total iff top
-- statement:
--   `top` is the **unique** total element: an element is total iff it equals `top`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise112.lean#L115-L120
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise112.lean#L115-L120

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_c6.hex_fa.Def_Scott1980_Neighborhood_Exercise112
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise112
open Scott1980.Neighborhood NeighborhoodSystem

theorem Scott1980.Neighborhood.Exercise112.isTotal_iff_top (x : neighborhoodSystem.Element) :
    neighborhoodSystem.IsTotal x ↔ x = top := by sorry
