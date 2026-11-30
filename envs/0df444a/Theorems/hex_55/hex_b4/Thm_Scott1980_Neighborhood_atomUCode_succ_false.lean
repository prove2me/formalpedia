-- Prove2me | Theorems.hex_55.hex_b4.Thm_Scott1980_Neighborhood_atomUCode_succ_false
-- name    : Scott1980.Neighborhood.atomUCode_succ_false
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:05:53.118267+00:00
-- url     : https://prove2.me/theorems/55b4c873-cb4e-5b77-95f5-a9207c894647
-- title:
--   Neighborhood: atom UCode succ false
-- statement:
--   **The closed form, "false"-branch** (mirroring `Theorem88.lean`'s `atomU_succ_eq`'s `else`
--   case): for non-junk `k` with bit `n` forced `false`, the depth-`(n+1)` atom is the depth-`n` atom
--   *minus* `YseqCode`. Two sub-cases on whether `k`'s own "positive twin" (bits agreeing below `n`,
--   bit `n` forced `true`) is itself junk: if junk, the whole depth-`n` atom is already disjoint from
--   `YseqCode`'s union (`atomUCode_disjoint_YseqCode_of_posTwin_empty`), so subtracting it changes
--   nothing; if non-junk, the twin's own code is literally `splitULeft (atomUCode P n k)` (unfolding
--   both `atomUCode_succ`'s at the shared ancestor), so `atomUCode_succ_true` applied to the twin
--   identifies `splitULeft`'s image with `YseqCode`'s contribution, and `splitU_union`/`splitU_disjoint`
--   finish the algebra `UX(splitURight c) = UX c \ UX(splitULeft c)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L1109-L1180
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L1109-L1180

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.atomUCode_succ_false {k n : ℕ} (hne : atomUEmpty P (n + 1) k = 0)
    (hδ : deltaOf k n = false) :
    UX (atomUCode P (n + 1) k) = UX (atomUCode P n k) \ UX (YseqCode P n) := by sorry
