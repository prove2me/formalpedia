-- Prove2me | Theorems.hex_64.hex_65.Thm_Scott1980_Neighborhood_iso_hom_unique
-- name    : Scott1980.Neighborhood.iso_hom_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:02:34.739322+00:00
-- url     : https://prove2.me/theorems/64650984-f8f6-5acc-be48-de52035c2d2b
-- title:
--   Neighborhood: iso hom unique
-- statement:
--   The isomorphism of Proposition 6.6 is **unique**: the homomorphism `A → B` realising it is the
--   only homomorphism between the two initial algebras.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition66.lean#L53-L54
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition66.lean#L53-L54

import Definitions.hex_5c.hex_68.Def_Scott1980_Neighborhood_Definition63
import Definitions.hex_9f.hex_4d.Def_Scott1980_Neighborhood_Proposition66
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
universe u
variable {Obj : Type u} [Category Obj] {T : Endofunctor Obj} {A B : TAlgebra T}

theorem Scott1980.Neighborhood.iso_hom_unique (hA : IsInitial A) (h : AlgHom A B) : h = hA.desc B := by sorry
