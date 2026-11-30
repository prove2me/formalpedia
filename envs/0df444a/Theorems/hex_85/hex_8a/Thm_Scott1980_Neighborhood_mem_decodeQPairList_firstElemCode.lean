-- Prove2me | Theorems.hex_85.hex_8a.Thm_Scott1980_Neighborhood_mem_decodeQPairList_firstElemCode
-- name    : Scott1980.Neighborhood.mem_decodeQPairList_firstElemCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:53:04.251233+00:00
-- url     : https://prove2.me/theorems/858a6fa1-520e-55cf-b65b-f409f72d5aad
-- title:
--   Neighborhood: mem decode QPair List first Elem Code
-- statement:
--   The Neighborhood construction uses the mem decode QPair List first Elem Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L190-L196
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L190-L196

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.mem_decodeQPairList_firstElemCode {c : ℕ} (hc : c ≠ 0) :
    decodeRatPair (firstElemCode c) ∈ decodeQPairList c := by sorry
