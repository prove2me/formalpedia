-- Prove2me | Theorems.hex_69.hex_72.Thm_Scott1980_Neighborhood_NeighborhoodSystem_optimalFix_le_sInf
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.optimalFix_le_sInf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:00:46.121243+00:00
-- url     : https://prove2.me/theorems/69721fb2-898c-587d-be79-f08fda2b070f
-- title:
--   Neighborhood System: optimal Fix le s Inf
-- statement:
--   `optimalFix S ⊑ ⋂S`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise416.lean#L64-L67
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise416.lean#L64-L67

import Definitions.hex_b9.hex_89.Def_Scott1980_Neighborhood_Exercise413
import Definitions.hex_9d.hex_e3.Def_Scott1980_Neighborhood_Exercise415
import Definitions.hex_8d.hex_b7.Def_Scott1980_Neighborhood_Exercise416
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.NeighborhoodSystem

theorem Scott1980.Neighborhood.NeighborhoodSystem.optimalFix_le_sInf (f : V.Element → V.Element) (hf : Monotone f) (S : Set V.Element)
    (hS : S.Nonempty) (hfix : ∀ s ∈ S, f s = s) :
    optimalFix f hf S hS hfix ≤ V.sInf S hS := by sorry
