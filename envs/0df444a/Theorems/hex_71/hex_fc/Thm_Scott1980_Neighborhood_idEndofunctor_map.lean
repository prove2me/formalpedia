-- Prove2me | Theorems.hex_71.hex_fc.Thm_Scott1980_Neighborhood_idEndofunctor_map
-- name    : Scott1980.Neighborhood.idEndofunctor_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:56:04.50238+00:00
-- url     : https://prove2.me/theorems/71fc68dd-1a09-4272-802b-76fa1c6e3a17
-- title:
--   Neighborhood: id Endofunctor map
-- statement:
--   The Neighborhood construction uses the id Endofunctor map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition68.lean#L78-L79
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition68.lean#L78-L79

import Definitions.hex_5c.hex_68.Def_Scott1980_Neighborhood_Definition63
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_38.hex_aa.Def_Scott1980_Neighborhood_Definition68
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
universe u

theorem Scott1980.Neighborhood.idEndofunctor_map {Obj : Type u} [Category Obj] {X Y : Obj}
    (f : Category.Hom X Y) : (idEndofunctor Obj).map f = f := by sorry

attribute [defeq] Scott1980.Neighborhood.idEndofunctor_map
