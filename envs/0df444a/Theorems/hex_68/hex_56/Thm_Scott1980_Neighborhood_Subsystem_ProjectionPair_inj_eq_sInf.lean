-- Prove2me | Theorems.hex_68.hex_56.Thm_Scott1980_Neighborhood_Subsystem_ProjectionPair_inj_eq_sInf
-- name    : Scott1980.Neighborhood.Subsystem.ProjectionPair.inj_eq_sInf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:14:22.734853+00:00
-- url     : https://prove2.me/theorems/68569381-b5e4-5ba1-a558-40e01e065a45
-- title:
--   Projection Pair: inj eq s Inf
-- statement:
--   **Exercise 6.25, second extremal formula.** `g(x) = ⊓ {y ∈ |ℰ| ∣ x ⊑ h(y)}`.
--
--   `g(x)` is the *least* member of the set (`x ⊑ h(g(x)) = x`, so `g(x)` is in it; every member is
--   `⊒ g(x)` by the Galois connection), hence it is the greatest lower bound.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise625.lean#L140-L145
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise625.lean#L140-L145

import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_51.hex_ea.Def_Scott1980_Neighborhood_Exercise625
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Subsystem
variable {α : Type*} {D E : NeighborhoodSystem α}
open Scott1980.Neighborhood.Subsystem Scott1980.Neighborhood.Subsystem.ProjectionPair

theorem Scott1980.Neighborhood.Subsystem.ProjectionPair.inj_eq_sInf (P : ProjectionPair D E) (x : D.Element) :
    P.inj.toElementMap x = E.sInf (P.upperSet x) (P.upperSet_nonempty x) := by sorry
