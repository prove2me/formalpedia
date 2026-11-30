-- Prove2me | Theorems.hex_5a.hex_cc.Thm_Scott1980_Neighborhood_forall_lt_decodeQPairList_canonListCode
-- name    : Scott1980.Neighborhood.forall_lt_decodeQPairList_canonListCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:03:07.301128+00:00
-- url     : https://prove2.me/theorems/5acc0dfa-ee61-522b-b151-d591ad1abfde
-- title:
--   Neighborhood: forall lt decode QPair List canon List Code
-- statement:
--   Every pair in `decodeQPairList (canonListCode c)` is already non-degenerate (this is
--   `canonFilterStep`'s whole point).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/UComputablePresentation.lean#L268-L271
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/UComputablePresentation.lean#L268-L271

import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.forall_lt_decodeQPairList_canonListCode (c : ℕ) :
    ∀ p ∈ decodeQPairList (canonListCode c), p.1 < p.2 := by sorry
