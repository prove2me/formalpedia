-- Prove2me | Theorems.hex_d9.hex_29.Thm_Scott1980_Neighborhood_Exercise722_coe_acceptFin
-- name    : Scott1980.Neighborhood.Exercise722.coe_acceptFin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:43:34.396242+00:00
-- url     : https://prove2.me/theorems/d929d0b6-7433-5174-ae52-ba211cb83865
-- title:
--   Exercise722: coe accept Fin
-- statement:
--   The Exercise722 construction uses the coe accept Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Equiv.lean#L47-L66
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Equiv.lean#L47-L66

import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
open Sum Set

theorem Scott1980.Neighborhood.Exercise722.coe_acceptFin : ∀ e : SExpr, (↑(acceptFin e) : Set (autState e)) = (toNFA e).accept
  := by sorry
