-- Prove2me | Theorems.hex_8a.hex_5d.Thm_Scott1980_Neighborhood_Theorem614_transport_heq
-- name    : Scott1980.Neighborhood.Theorem614.transport_heq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:30:29.833854+00:00
-- url     : https://prove2.me/theorems/8a5dd228-93d7-5d85-9dec-a915ec0ac4d5
-- title:
--   Theorem614: transport heq
-- statement:
--   Transport of a `Hom X X` along an object equality is heterogeneously equal to itself.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem614.lean#L398-L400
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem614.lean#L398-L400

import Definitions.hex_b9.hex_48.Def_Scott1980_Neighborhood_Definition613
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_66.hex_a0.Def_Scott1980_Neighborhood_Theorem614
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
universe w
open Scott1980.Neighborhood.Theorem614
variable {α : Type w}

theorem Scott1980.Neighborhood.Theorem614.transport_heq {Obj : Type*} [Category Obj] {X Y : Obj} (e : X = Y)
    (f : Category.Hom X X) : HEq (e ▸ f : Category.Hom Y Y) f := by sorry
