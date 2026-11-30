-- Prove2me | Theorems.hex_7b.hex_e9.Thm_Scott1980_Neighborhood_qDen_ratMidCode
-- name    : Scott1980.Neighborhood.qDen_ratMidCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:09:38.925134+00:00
-- url     : https://prove2.me/theorems/7be9e227-abc1-5ff5-a489-97850f38350e
-- title:
--   Neighborhood: q Den rat Mid Code
-- statement:
--   The Neighborhood construction uses the q Den rat Mid Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L268-L277
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L268-L277

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.qDen_ratMidCode (c1 c2 : ℕ) : qDen (ratMidCode (Nat.pair c1 c2)) = qDen c1 * qDen c2 * 2 := by sorry
