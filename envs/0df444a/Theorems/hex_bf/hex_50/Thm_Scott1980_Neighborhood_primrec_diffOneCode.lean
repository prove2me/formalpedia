-- Prove2me | Theorems.hex_bf.hex_50.Thm_Scott1980_Neighborhood_primrec_diffOneCode
-- name    : Scott1980.Neighborhood.primrec_diffOneCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:53.459149+00:00
-- url     : https://prove2.me/theorems/bf50b413-b18c-5095-85a1-848c80441261
-- title:
--   Neighborhood: primrec diff One Code
-- statement:
--   The Neighborhood construction uses the primrec diff One Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L233-L245
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L233-L245

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.primrec_diffOneCode : Nat.Primrec diffOneCode := by sorry
