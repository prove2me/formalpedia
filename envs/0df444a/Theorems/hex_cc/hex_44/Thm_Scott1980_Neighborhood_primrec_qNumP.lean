-- Prove2me | Theorems.hex_cc.hex_44.Thm_Scott1980_Neighborhood_primrec_qNumP
-- name    : Scott1980.Neighborhood.primrec_qNumP
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:08:00.696973+00:00
-- url     : https://prove2.me/theorems/cc44931d-81d7-5223-bd59-4105b64eeb8f
-- title:
--   Neighborhood: primrec q Num P
-- statement:
--   The Neighborhood construction uses the primrec q Num P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L115-L115
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L115-L115

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.primrec_qNumP : Nat.Primrec qNumP := by sorry
