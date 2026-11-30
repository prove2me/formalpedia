-- Prove2me | Theorems.hex_c2.hex_07.Thm_Scott1980_Neighborhood_Exercise722_coe_stepFin
-- name    : Scott1980.Neighborhood.Exercise722.coe_stepFin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:44:39.461367+00:00
-- url     : https://prove2.me/theorems/c207fc21-f532-40e5-a6b2-6315294a7457
-- title:
--   Exercise722: coe step Fin
-- statement:
--   The Exercise722 construction uses the coe step Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Equiv.lean#L216-L226
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Equiv.lean#L216-L226

import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
open Sum Set

theorem Scott1980.Neighborhood.Exercise722.coe_stepFin (e : SExpr) (S : Finset (autState e)) (c : Bool) :
    (↑(stepFin e S c) : Set (autState e)) = (toNFA e).stepSet ↑S c := by sorry
