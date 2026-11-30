-- Prove2me | Theorems.hex_7c.hex_0c.Thm_Scott1980_Neighborhood_Subsystem_ProjectionPair_lowerSet_directed
-- name    : Scott1980.Neighborhood.Subsystem.ProjectionPair.lowerSet_directed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:14:11.523811+00:00
-- url     : https://prove2.me/theorems/7c0cb1a1-07fd-5d15-8c6d-02f35430d771
-- title:
--   Projection Pair: lower Set directed
-- statement:
--   **Exercise 6.25 — "check that the set on the right is directed".** Any two members of
--   `{x ∣ g(x) ⊑ y}` have a common upper bound *inside the set*, namely `h(y)` itself (the down-set of
--   `h(y)` has `h(y)` as a top, so it is trivially directed).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise625.lean#L103-L108
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise625.lean#L103-L108

import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_51.hex_ea.Def_Scott1980_Neighborhood_Exercise625
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Subsystem
variable {α : Type*} {D E : NeighborhoodSystem α}
open Scott1980.Neighborhood.Subsystem Scott1980.Neighborhood.Subsystem.ProjectionPair

theorem Scott1980.Neighborhood.Subsystem.ProjectionPair.lowerSet_directed (P : ProjectionPair D E) (y : E.Element) :
    ∀ a ∈ P.lowerSet y, ∀ b ∈ P.lowerSet y,
      ∃ c ∈ P.lowerSet y, a ≤ c ∧ b ≤ c := by sorry
