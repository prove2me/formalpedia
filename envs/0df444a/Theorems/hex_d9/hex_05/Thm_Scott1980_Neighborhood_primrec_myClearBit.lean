-- Prove2me | Theorems.hex_d9.hex_05.Thm_Scott1980_Neighborhood_primrec_myClearBit
-- name    : Scott1980.Neighborhood.primrec_myClearBit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:32:57.075166+00:00
-- url     : https://prove2.me/theorems/d9055100-e422-5a2f-8337-25a634154fb5
-- title:
--   Neighborhood: primrec my Clear Bit
-- statement:
--   The Neighborhood construction uses the primrec my Clear Bit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L151-L153
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L151-L153

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.primrec_myClearBit : Nat.Primrec (fun t => myClearBit t.unpair.1 t.unpair.2) := by sorry
