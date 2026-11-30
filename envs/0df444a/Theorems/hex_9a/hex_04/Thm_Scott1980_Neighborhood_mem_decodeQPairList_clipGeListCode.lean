-- Prove2me | Theorems.hex_9a.hex_04.Thm_Scott1980_Neighborhood_mem_decodeQPairList_clipGeListCode
-- name    : Scott1980.Neighborhood.mem_decodeQPairList_clipGeListCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:03:33.757329+00:00
-- url     : https://prove2.me/theorems/9a043880-1f39-5793-bc21-875e45db58ac
-- title:
--   Neighborhood: mem decode QPair List clip Ge List Code
-- statement:
--   The Neighborhood construction uses the mem decode QPair List clip Ge List Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L148-L160
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L148-L160

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.mem_decodeQPairList_clipGeListCode (m c : ℕ) (p : ℚ × ℚ) :
    p ∈ decodeQPairList (clipGeListCode m c) ↔
      ∃ p0 ∈ decodeQPairList c, p = qpClipGe (decodeRat m) p0 := by sorry
