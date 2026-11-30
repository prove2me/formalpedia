-- Prove2me | Theorems.hex_4d.hex_6f.Thm_Scott1980_Neighborhood_NeighborhoodSystem_optimalFix_isFixed
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.optimalFix_isFixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:16:59.865586+00:00
-- url     : https://prove2.me/theorems/4d6f2614-294d-50e6-a2b6-50a2d1acd9fe
-- title:
--   Neighborhood System: optimal Fix is Fixed
-- statement:
--   `optimalFix S` is a fixed point.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise416.lean#L58-L61
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise416.lean#L58-L61

import Definitions.hex_b9.hex_89.Def_Scott1980_Neighborhood_Exercise413
import Definitions.hex_9d.hex_e3.Def_Scott1980_Neighborhood_Exercise415
import Definitions.hex_8d.hex_b7.Def_Scott1980_Neighborhood_Exercise416
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.NeighborhoodSystem

theorem Scott1980.Neighborhood.NeighborhoodSystem.optimalFix_isFixed (f : V.Element → V.Element) (hf : Monotone f) (S : Set V.Element)
    (hS : S.Nonempty) (hfix : ∀ s ∈ S, f s = s) :
    f (optimalFix f hf S hS hfix) = optimalFix f hf S hS hfix := by sorry
