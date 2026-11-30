-- Prove2me | Theorems.hex_a3.hex_d5.Thm_Scott1980_Neighborhood_Exercise722_coe_stepFinSingle
-- name    : Scott1980.Neighborhood.Exercise722.coe_stepFinSingle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:43:37.892272+00:00
-- url     : https://prove2.me/theorems/a3d56ca8-179a-507f-9126-5c6c28a28c31
-- title:
--   Exercise722: coe step Fin Single
-- statement:
--   The Exercise722 construction uses the coe step Fin Single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Equiv.lean#L146-L210
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Equiv.lean#L146-L210

import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
open Sum Set

theorem Scott1980.Neighborhood.Exercise722.coe_stepFinSingle : ∀ (e : SExpr) (s : autState e) (c : Bool),
    (↑(stepFinSingle e s c) : Set (autState e)) = (toNFA e).step s c
  := by sorry
