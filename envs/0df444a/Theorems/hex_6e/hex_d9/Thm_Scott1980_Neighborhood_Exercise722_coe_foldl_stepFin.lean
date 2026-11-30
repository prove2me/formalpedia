-- Prove2me | Theorems.hex_6e.hex_d9.Thm_Scott1980_Neighborhood_Exercise722_coe_foldl_stepFin
-- name    : Scott1980.Neighborhood.Exercise722.coe_foldl_stepFin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:43:44.067384+00:00
-- url     : https://prove2.me/theorems/6ed94a13-921c-5c2c-b840-de13a2b39fd1
-- title:
--   Exercise722: coe foldl step Fin
-- statement:
--   The Exercise722 construction uses the coe foldl step Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Equiv.lean#L233-L239
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Equiv.lean#L233-L239

import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
open Sum Set

theorem Scott1980.Neighborhood.Exercise722.coe_foldl_stepFin (e : SExpr) (w : List Bool) (S : Finset (autState e)) :
    (↑(w.foldl (stepFin e) S) : Set (autState e)) = (toNFA e).evalFrom ↑S w := by sorry
