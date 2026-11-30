-- Prove2me | Theorems.hex_78.hex_a1.Thm_Scott1980_Neighborhood_primrec_qpCombineBop
-- name    : Scott1980.Neighborhood.primrec_qpCombineBop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:50.29659+00:00
-- url     : https://prove2.me/theorems/78a14aeb-0bb3-41c5-bb29-a37a82ec0471
-- title:
--   Neighborhood: primrec qp Combine Bop
-- statement:
--   The Neighborhood construction uses the primrec qp Combine Bop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L70-L80
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L70-L80

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.primrec_qpCombineBop : Nat.Primrec qpCombineBop := by sorry
