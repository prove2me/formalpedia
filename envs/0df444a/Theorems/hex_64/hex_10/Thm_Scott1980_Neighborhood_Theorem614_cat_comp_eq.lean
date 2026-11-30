-- Prove2me | Theorems.hex_64.hex_10.Thm_Scott1980_Neighborhood_Theorem614_cat_comp_eq
-- name    : Scott1980.Neighborhood.Theorem614.cat_comp_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:05:51.619558+00:00
-- url     : https://prove2.me/theorems/64103db1-a344-5e36-a072-9388204a2550
-- title:
--   Theorem614: cat comp eq
-- statement:
--   In the category of domains, `⊚` (categorical composition) is `ApproximableMap.comp`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem614.lean#L382-L383
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem614.lean#L382-L383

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

theorem Scott1980.Neighborhood.Theorem614.cat_comp_eq {X Y Z : DomainObj} (g : Category.Hom Y Z) (f : Category.Hom X Y) :
    g ⊚ f = g.comp f := by sorry
