-- Prove2me | Theorems.hex_b0.hex_62.Thm_Scott1980_Neighborhood_NeighborhoodSystem_isOpen_basicOpen
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.isOpen_basicOpen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:36:24.546319+00:00
-- url     : https://prove2.me/theorems/b062e38b-1f9f-5898-9333-02571def587d
-- title:
--   Neighborhood System: is Open basic Open
-- statement:
--   **Exercise 1.22.** Each basic neighbourhood `[X]` is open.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise122.lean#L104-L105
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise122.lean#L104-L105

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Topology.Inseparable
import Definitions.hex_16.hex_43.Def_Scott1980_Neighborhood_Exercise122
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.isOpen_basicOpen (X : Set α) : IsOpen (V.basicOpen X) := by sorry
