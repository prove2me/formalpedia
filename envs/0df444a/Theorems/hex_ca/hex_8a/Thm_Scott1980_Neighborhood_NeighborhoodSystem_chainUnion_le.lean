-- Prove2me | Theorems.hex_ca.hex_8a.Thm_Scott1980_Neighborhood_NeighborhoodSystem_chainUnion_le
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.chainUnion_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:15:46.461277+00:00
-- url     : https://prove2.me/theorems/ca8af6f7-bab6-5d70-96d8-a6ca546de033
-- title:
--   Neighborhood System: chain Union le
-- statement:
--   `chainUnion C` is the least upper bound of the chain: an upper bound `y` of every member
--   dominates it.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise415.lean#L44-L47
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise415.lean#L44-L47

import Definitions.hex_8d.hex_80.Def_Scott1980_Neighborhood_Exercise124
import Definitions.hex_b9.hex_89.Def_Scott1980_Neighborhood_Exercise413
import Definitions.hex_9d.hex_e3.Def_Scott1980_Neighborhood_Exercise415
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.NeighborhoodSystem

theorem Scott1980.Neighborhood.NeighborhoodSystem.chainUnion_le (C : Set V.Element) (hne : C.Nonempty) (hchain : IsChain (· ≤ ·) C)
    {y : V.Element} (hy : ∀ x ∈ C, x ≤ y) : V.chainUnion C hne hchain ≤ y := by sorry
