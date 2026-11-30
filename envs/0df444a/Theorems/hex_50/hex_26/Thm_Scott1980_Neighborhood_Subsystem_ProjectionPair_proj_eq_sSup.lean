-- Prove2me | Theorems.hex_50.hex_26.Thm_Scott1980_Neighborhood_Subsystem_ProjectionPair_proj_eq_sSup
-- name    : Scott1980.Neighborhood.Subsystem.ProjectionPair.proj_eq_sSup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:15:34.276642+00:00
-- url     : https://prove2.me/theorems/50265c6a-8dbc-595f-8be4-eb10de02a3b7
-- title:
--   Projection Pair: proj eq s Sup
-- statement:
--   **Exercise 6.25, first extremal formula.** `h(y) = ⊔ {x ∈ |𝒟| ∣ g(x) ⊑ y}`.
--
--   `h(y)` is the *greatest* member of the set (`g(h(y)) ⊑ y`, so `h(y)` is in it; every member is
--   `⊑ h(y)` by the Galois connection), hence it is the least upper bound.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise625.lean#L114-L118
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise625.lean#L114-L118

import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_51.hex_ea.Def_Scott1980_Neighborhood_Exercise625
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Subsystem
variable {α : Type*} {D E : NeighborhoodSystem α}
open Scott1980.Neighborhood.Subsystem Scott1980.Neighborhood.Subsystem.ProjectionPair

theorem Scott1980.Neighborhood.Subsystem.ProjectionPair.proj_eq_sSup (P : ProjectionPair D E) (y : E.Element) :
    P.proj.toElementMap y = D.sSup (P.lowerSet y) (P.lowerSet_bounded y) := by sorry
