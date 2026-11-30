-- Prove2me | Theorems.hex_62.hex_47.Thm_Scott1980_Neighborhood_forall_lt_decodeQPairList_canonCode
-- name    : Scott1980.Neighborhood.forall_lt_decodeQPairList_canonCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:53:40.318898+00:00
-- url     : https://prove2.me/theorems/62479d60-54df-5da2-83d9-d312146f0067
-- title:
--   Neighborhood: forall lt decode QPair List canon Code
-- statement:
--   **Every pair in `decodeQPairList (canonCode c)` is non-degenerate** — both branches of
--   `canonCode` (the filtered list, or the `[masterPairCode]` fallback) only ever produce
--   `p.1 < p.2` pairs. This is what lets `splitU` (Theorem 8.8(b) Part 4) safely pick the *first*
--   pair of `decodeQPairList (canonCode n)` as its midpoint-split witness, with no search needed.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/UComputablePresentation.lean#L332-L346
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/UComputablePresentation.lean#L332-L346

import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.forall_lt_decodeQPairList_canonCode (c : ℕ) :
    ∀ p ∈ decodeQPairList (canonCode c), p.1 < p.2 := by sorry
