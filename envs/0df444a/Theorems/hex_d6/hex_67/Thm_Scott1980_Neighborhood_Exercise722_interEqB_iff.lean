-- Prove2me | Theorems.hex_d6.hex_67.Thm_Scott1980_Neighborhood_Exercise722_interEqB_iff
-- name    : Scott1980.Neighborhood.Exercise722.interEqB_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:44:39.970555+00:00
-- url     : https://prove2.me/theorems/d6670c84-ae10-5a87-b2bc-48667fba0a2d
-- title:
--   Exercise722: inter Eq B iff
-- statement:
--   The Exercise722 construction uses the inter Eq B iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Equiv.lean#L362-L364
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Equiv.lean#L362-L364

import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
open Sum Set

theorem Scott1980.Neighborhood.Exercise722.interEqB_iff (e1 e2 : SExpr) : interEqB e1 e2 = true ↔ denote e1 = denote e2 := by sorry
