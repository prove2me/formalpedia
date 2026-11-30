-- Prove2me | Theorems.hex_b2.hex_2e.Thm_Scott1980_Neighborhood_NeighborhoodSystem_isOpen_iff_isOpenFilter
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.isOpen_iff_isOpenFilter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:43.691424+00:00
-- url     : https://prove2.me/theorems/b22e79b5-7073-44aa-ab00-8ff3429e75ad
-- title:
--   Neighborhood System: is Open iff is Open Filter
-- statement:
--   `IsOpen` for `|𝒟|` is exactly Scott's condition (ii).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise122.lean#L101-L101
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise122.lean#L101-L101

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Topology.Inseparable
import Definitions.hex_16.hex_43.Def_Scott1980_Neighborhood_Exercise122
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.isOpen_iff_isOpenFilter (U : Set V.Element) : IsOpen U ↔ V.IsOpenFilter U := by sorry
