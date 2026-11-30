-- Prove2me | Theorems.hex_4e.hex_c0.Thm_Scott1980_Neighborhood_Theorem614_isoOfEq_conj
-- name    : Scott1980.Neighborhood.Theorem614.isoOfEq_conj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:32:58.720663+00:00
-- url     : https://prove2.me/theorems/4ec0a889-7aae-5aee-a45a-54c761fa4c06
-- title:
--   Theorem614: iso Of Eq conj
-- statement:
--   Conjugation by the identity isomorphism `isoOfEq e` is the object-transport along `e`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem614.lean#L403-L408
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem614.lean#L403-L408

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

theorem Scott1980.Neighborhood.Theorem614.isoOfEq_conj {Obj : Type*} [Category Obj] {X Y : Obj} (e : X = Y)
    (f : Category.Hom X X) :
    (isoOfEq e).hom ⊚ f ⊚ (isoOfEq e).inv = (e ▸ f : Category.Hom Y Y) := by sorry
