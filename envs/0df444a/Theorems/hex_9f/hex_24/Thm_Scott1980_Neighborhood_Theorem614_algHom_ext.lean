-- Prove2me | Theorems.hex_9f.hex_24.Thm_Scott1980_Neighborhood_Theorem614_algHom_ext
-- name    : Scott1980.Neighborhood.Theorem614.algHom_ext
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:39:36.237502+00:00
-- url     : https://prove2.me/theorems/9f24a1d6-1a58-5b77-96c3-2c86f9dc054b
-- title:
--   Theorem614: alg Hom ext
-- statement:
--   Two algebra homomorphisms with equal underlying maps are equal (the commuting square is a
--   `Prop`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem614.lean#L560-L562
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem614.lean#L560-L562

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

theorem Scott1980.Neighborhood.Theorem614.algHom_ext {Obj : Type*} [Category Obj] {T : Endofunctor Obj} {A B : TAlgebra T}
    {g g' : AlgHom A B} (h : g.hom = g'.hom) : g = g' := by sorry
