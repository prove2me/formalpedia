-- Prove2me | Theorems.hex_56.hex_12.Thm_Scott1980_Neighborhood_arrowComb_eq
-- name    : Scott1980.Neighborhood.arrowComb_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:31:37.427358+00:00
-- url     : https://prove2.me/theorems/561212cc-e57f-5a5f-858b-024a617e3f9c
-- title:
--   Neighborhood: arrow Comb eq
-- statement:
--   The Neighborhood construction uses the arrow Comb eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L179-L180
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L179-L180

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

theorem Scott1980.Neighborhood.arrowComb_eq (a b : ApproximableMap U U) :
    arrowComb a b = iArrow.comp ((lamComb a b).comp jArrow) := by sorry
