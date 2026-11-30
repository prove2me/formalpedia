-- Prove2me | Theorems.hex_d0.hex_93.Thm_Scott1980_Neighborhood_atomUCode_disjoint
-- name    : Scott1980.Neighborhood.atomUCode_disjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:00:04.944063+00:00
-- url     : https://prove2.me/theorems/d09390e0-af7d-52cb-a790-c11788632e5a
-- title:
--   Neighborhood: atom UCode disjoint
-- statement:
--   **The core `(vii)(1)` result**: at every depth `n`, atoms for bit-sources disagreeing somewhere
--   below `n` are disjoint on the `U`-side, *provided both are still `D`-side non-empty*. Proved by
--   induction on `n`, mirroring `atomU_invariant`'s disjointness clause: either the disagreement is
--   already below `n - 1` (recurse, then shrink both sides via `atomUCode_subset`), or it is exactly at
--   the last bit (use `atomUCodeState_congr` to identify the shared depth-`(n-1)` ancestor, then
--   `splitU_disjoint`, since both survive to depth `n` iff that step was a genuine split).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L617-L675
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L617-L675

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.atomUCode_disjoint :
    ∀ n k k', atomUEmpty P n k = 0 → atomUEmpty P n k' = 0 → (∃ i < n, deltaOf k i ≠ deltaOf k' i) →
      UX (atomUCode P n k) ∩ UX (atomUCode P n k') = ∅ := by sorry
