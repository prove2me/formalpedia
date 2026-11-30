-- Prove2me | Theorems.hex_ae.hex_22.Thm_Scott1980_Neighborhood_NeighborhoodSystem_isOpen_isUpperSet
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.isOpen_isUpperSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:28:03.773285+00:00
-- url     : https://prove2.me/theorems/ae2268d8-48c1-5c75-a1ff-45859826a2df
-- title:
--   Neighborhood System: is Open is Upper Set
-- statement:
--   **Exercise 1.22, condition (i).** Every open set is upward closed under the approximation order
--   `⊑`: if `x ∈ 𝒰` and `x ⊑ y` then `y ∈ 𝒰`. (This is a *consequence* of (ii): the basic
--   neighbourhood `[X] ⊆ 𝒰` witnessing `x ∈ 𝒰` also contains every `y ⊒ x`.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise122.lean#L110-L114
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise122.lean#L110-L114

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Topology.Inseparable
import Definitions.hex_16.hex_43.Def_Scott1980_Neighborhood_Exercise122
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.isOpen_isUpperSet {U : Set V.Element} (hU : IsOpen U) :
    ∀ ⦃x y : V.Element⦄, x ∈ U → x ≤ y → y ∈ U := by sorry
