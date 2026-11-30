-- Prove2me | Theorems.hex_60.hex_14.Thm_Scott1980_Neighborhood_mem_UX_YseqCode_iff
-- name    : Scott1980.Neighborhood.mem_UX_YseqCode_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:57:53.601523+00:00
-- url     : https://prove2.me/theorems/6014d99c-d840-523a-9c69-aee3969cda66
-- title:
--   Neighborhood: mem UX Yseq Code iff
-- statement:
--   **The closed-form membership characterization of `YseqCode`** — the "Set-level closed form"
--   this part exists to supply: a point lies in `UX (YseqCode P n)` iff it lies in some genuine
--   (non-junk) depth-`(n+1)` atom with bit `n` forced `1`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L982-L985
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L982-L985

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.mem_UX_YseqCode_iff (n : ℕ) (z : ℚ) :
    z ∈ UX (YseqCode P n) ↔
      ∃ i < 2 ^ n, atomUEmpty P (n + 1) (i + 2 ^ n) = 0 ∧ z ∈ UX (atomUCode P (n + 1) (i + 2 ^ n)) := by sorry
