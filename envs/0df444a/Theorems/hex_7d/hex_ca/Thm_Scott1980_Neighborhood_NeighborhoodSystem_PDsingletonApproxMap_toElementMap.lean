-- Prove2me | Theorems.hex_7d.hex_ca.Thm_Scott1980_Neighborhood_NeighborhoodSystem_PDsingletonApproxMap_toElementMap
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.PDsingletonApproxMap_toElementMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:46:37.580263+00:00
-- url     : https://prove2.me/theorems/7dca9371-e38d-5bc0-ae46-ee3303a3f8d0
-- title:
--   Neighborhood System: PDsingleton Approx Map to Element Map
-- statement:
--   **Proposition 7.12 — action of `λ x. {x}`.** `(λ x. {x})(x) = {x}` for every `x ∈ |𝒟|`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition712.lean#L130-L145
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition712.lean#L130-L145

import Definitions.hex_c2.hex_16.Def_Scott1980_Neighborhood_Definition711
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Mathlib.Tactic
import Definitions.hex_44.hex_6d.Def_Scott1980_Neighborhood_Proposition712
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂ Domain.Recursive
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.PDsingletonApproxMap_toElementMap (x : V.Element) :
    (PDsingletonApproxMap (V := V)).toElementMap x = V.PDsingleton x := by sorry
