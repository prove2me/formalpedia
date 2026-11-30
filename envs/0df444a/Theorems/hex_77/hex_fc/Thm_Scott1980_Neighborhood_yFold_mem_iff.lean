-- Prove2me | Theorems.hex_77.hex_fc.Thm_Scott1980_Neighborhood_yFold_mem_iff
-- name    : Scott1980.Neighborhood.yFold_mem_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:05:37.562164+00:00
-- url     : https://prove2.me/theorems/77fc059c-7986-561f-9321-9b8960ed1d42
-- title:
--   Neighborhood: y Fold mem iff
-- statement:
--   **The membership form of `yFold`'s correctness**: once a non-junk bit-source has been found
--   below `N`, the running code's `UX`-image is exactly the union of the genuine (non-junk) atoms
--   seen so far.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L921-L959
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L921-L959

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.yFold_mem_iff (n : ℕ) :
    ∀ N, (yFold P n N).unpair.1 = 1 →
      ∀ z : ℚ, z ∈ UX (yFold P n N).unpair.2 ↔
        ∃ i < N, atomUEmpty P (n + 1) (i + 2 ^ n) = 0 ∧ z ∈ UX (atomUCode P (n + 1) (i + 2 ^ n)) := by sorry
