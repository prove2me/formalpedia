-- Prove2me | Theorems.hex_64.hex_29.Thm_Scott1980_Neighborhood_Example61_inSharp_le_iff
-- name    : Scott1980.Neighborhood.Example61.inSharp_le_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:58:10.166302+00:00
-- url     : https://prove2.me/theorems/64297886-693d-52b8-88d5-bf8f030fa1ce
-- title:
--   Example61: in Sharp le iff
-- statement:
--   **Example 6.1 (Scott 1981, PRG-19).** `λx. x^§` is an *isomorphic injection*: `x^§ ⊑ x'^§ ↔ x ⊑ x'`
--   (in particular one-one).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example61.lean#L666-L675
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example61.lean#L666-L675

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_42.hex_a7.Def_Scott1980_Neighborhood_Exercise319Sum
import Definitions.hex_0b.hex_41.Def_Scott1980_Neighborhood_Example61
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
open Scott1980.Neighborhood.Example61
variable {α : Type*}
variable (D : NeighborhoodSystem α) (hD : ∀ X, D.mem X → X.Nonempty)
include hD

theorem Scott1980.Neighborhood.Example61.inSharp_le_iff {x x' : D.Element} : inSharp D hD x ≤ inSharp D hD x' ↔ x ≤ x' := by sorry
