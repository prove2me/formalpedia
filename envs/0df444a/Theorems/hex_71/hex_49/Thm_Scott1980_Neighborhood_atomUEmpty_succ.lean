-- Prove2me | Theorems.hex_71.hex_49.Thm_Scott1980_Neighborhood_atomUEmpty_succ
-- name    : Scott1980.Neighborhood.atomUEmpty_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:55:43.432576+00:00
-- url     : https://prove2.me/theorems/7149ad7d-5dcd-5dc6-8d41-1be37ed59f05
-- title:
--   Neighborhood: atom UEmpty succ
-- statement:
--   The two hypothetical checks appearing in `atomUCode_succ` are exactly `atomUEmpty` at depth
--   `n + 1`, evaluated at whichever of the two bit-sources through `n` realizes each hypothesis. In
--   particular, for the *actual* bit-source `k` itself: whichever branch `(k/2^n)%2` selects reproduces
--   `atomUEmpty P (n+1) k` verbatim.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L494-L502
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L494-L502

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.atomUEmpty_succ (k n : ℕ) :
    atomUEmpty P (n + 1) k =
      selectFn ((k / 2 ^ n) % 2)
        (datomDec P (Nat.pair (Nat.pair n (atomUPos P n k) + 1) (atomUNeg P n k)))
        (datomDec P (Nat.pair (atomUPos P n k) (Nat.pair n (atomUNeg P n k) + 1))) := by sorry
