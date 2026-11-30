-- Prove2me | Theorems.hex_55.hex_62.Thm_Scott1980_Neighborhood_Exercise511_tail_apply
-- name    : Scott1980.Neighborhood.Exercise511.tail_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:52:08.775824+00:00
-- url     : https://prove2.me/theorems/556204ca-d951-537a-b933-52e55599ce3f
-- title:
--   Exercise511: tail apply
-- statement:
--   The Exercise511 construction uses the tail apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise511.lean#L88-L91
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise511.lean#L88-L91

import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_c6.hex_18.Def_Scott1980_Neighborhood_Exercise511
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise511
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.Exercise511.tail_apply (z : (iterSys V).Element) :
    (tail V).toElementMap z = ofSeq (fun n => component z (n + 1)) := by sorry
