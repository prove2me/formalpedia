-- Prove2me | Theorems.hex_54.hex_5b.Thm_Scott1980_Neighborhood_Subsystem_ProjectionPair_inj_sSup
-- name    : Scott1980.Neighborhood.Subsystem.ProjectionPair.inj_sSup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:14:27.864313+00:00
-- url     : https://prove2.me/theorems/545b1ad8-65eb-5bce-be55-72c784b2d59a
-- title:
--   Projection Pair: inj s Sup
-- statement:
--   **Exercise 6.25 — `g` preserves `⊔` (not just *directed* unions).** For any bounded set `S`,
--   `g(⊔S) = ⊔ {g(s) ∣ s ∈ S}`. This is the characteristic property of a lower adjoint.
--
--   * `⊒`: `g(⊔S)` is an upper bound of `{g(s)}` since `s ⊑ ⊔S` and `g` is monotone.
--   * `⊑`: by the Galois connection it suffices that `⊔S ⊑ h(⊔{g(s)})`, i.e. that each `s ⊑ h(⊔{g(s)})`;
--     by the Galois connection again this is `g(s) ⊑ ⊔{g(s)}`, true by `le_sSup`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise625.lean#L165-L174
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise625.lean#L165-L174

import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_51.hex_ea.Def_Scott1980_Neighborhood_Exercise625
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Subsystem
variable {α : Type*} {D E : NeighborhoodSystem α}
open Scott1980.Neighborhood.Subsystem Scott1980.Neighborhood.Subsystem.ProjectionPair

theorem Scott1980.Neighborhood.Subsystem.ProjectionPair.inj_sSup (P : ProjectionPair D E) {S : Set D.Element} (hS : D.Bounded S) :
    P.inj.toElementMap (D.sSup S hS) =
      E.sSup (P.inj.toElementMap '' S) (P.inj_bounded hS) := by sorry
