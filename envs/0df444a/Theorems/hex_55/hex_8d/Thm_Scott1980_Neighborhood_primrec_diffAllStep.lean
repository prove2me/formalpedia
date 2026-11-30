-- Prove2me | Theorems.hex_55.hex_8d.Thm_Scott1980_Neighborhood_primrec_diffAllStep
-- name    : Scott1980.Neighborhood.primrec_diffAllStep
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:12:08.713247+00:00
-- url     : https://prove2.me/theorems/558d958b-be30-542e-8129-b41dc1c836b1
-- title:
--   Neighborhood: primrec diff All Step
-- statement:
--   The Neighborhood construction uses the primrec diff All Step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L297-L302
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L297-L302

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.primrec_diffAllStep : Nat.Primrec diffAllStep := by sorry
