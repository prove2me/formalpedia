-- Prove2me | Theorems.hex_c4.hex_fe.Thm_Scott1980_Neighborhood_primrec_qDen
-- name    : Scott1980.Neighborhood.primrec_qDen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:09:20.597389+00:00
-- url     : https://prove2.me/theorems/c4fee4a5-d7cd-5c5b-a016-b140f1424f8e
-- title:
--   Neighborhood: primrec q Den
-- statement:
--   The Neighborhood construction uses the primrec q Den property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L117-L118
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L117-L118

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.primrec_qDen : Nat.Primrec qDen := by sorry
