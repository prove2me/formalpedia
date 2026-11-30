-- Prove2me | Theorems.hex_99.hex_ee.Thm_Scott1980_Neighborhood_toElementMap_le_of_comp_le_idMap
-- name    : Scott1980.Neighborhood.toElementMap_le_of_comp_le_idMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:30:03.380429+00:00
-- url     : https://prove2.me/theorems/99ee42c4-f586-59de-b071-723555427823
-- title:
--   Neighborhood: to Element Map le of comp le id Map
-- statement:
--   If `i ∘ j ≤ I_E`, then `i(j(x)) ≤ x` for every `x ∈ |E|`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L78-L81
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L78-L81

import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.toElementMap_le_of_comp_le_idMap {i : ApproximableMap D E} {j : ApproximableMap E D}
    (hij : i.comp j ≤ idMap E) (x : E.Element) : i.toElementMap (j.toElementMap x) ≤ x := by sorry
