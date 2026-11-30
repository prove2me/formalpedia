-- Prove2me | Theorems.hex_a4.hex_7a.Thm_Scott1980_Neighborhood_qpNonemptyBop_eq_one_iff
-- name    : Scott1980.Neighborhood.qpNonemptyBop_eq_one_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:15:59.355196+00:00
-- url     : https://prove2.me/theorems/a47a2dcd-9578-503d-a923-4e2ee8bdaec3
-- title:
--   Neighborhood: qp Nonempty Bop eq one iff
-- statement:
--   The Neighborhood construction uses the qp Nonempty Bop eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L402-L404
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L402-L404

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.qpNonemptyBop_eq_one_iff (e : ℕ) :
    qpNonemptyBop e = 1 ↔ (decodeRatPair e).1 < (decodeRatPair e).2 := by sorry
