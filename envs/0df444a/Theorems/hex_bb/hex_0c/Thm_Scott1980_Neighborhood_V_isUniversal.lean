-- Prove2me | Theorems.hex_bb.hex_0c.Thm_Scott1980_Neighborhood_V_isUniversal
-- name    : Scott1980.Neighborhood.V_isUniversal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:01:14.088221+00:00
-- url     : https://prove2.me/theorems/bb0cf4e4-ff9b-40a0-9d7d-6fed62d906ed
-- title:
--   Neighborhood: V is Universal
-- statement:
--   **Exercise 8.17, Part 3.** Exercise 8.12's `V` (a `NeighborhoodSystem ℕ`, built from `2^kℕ+ℓ` —
--   literally a *different* neighbourhood system from `U : NeighborhoodSystem ℚ`, not merely a
--   relabelling) is a universal domain, since it is effectively isomorphic to `𝒰` (`effectiveIso812_UV`,
--   Exercise 8.12's headline) and universality transports along isomorphism.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise817.lean#L199-L200
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise817.lean#L199-L200

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Subsystem
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}

theorem Scott1980.Neighborhood.V_isUniversal : IsUniversal.{u} V := by sorry
