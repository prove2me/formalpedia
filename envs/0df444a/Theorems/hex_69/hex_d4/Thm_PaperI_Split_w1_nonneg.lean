-- Prove2me | Theorems.hex_69.hex_d4.Thm_PaperI_Split_w1_nonneg
-- name    : PaperI.Split.w1_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:43:32.619652+00:00
-- url     : https://prove2.me/theorems/69d49a44-09e6-42bf-8e01-85cc2dc65c98
-- title:
--   Split: w1 nonneg
-- statement:
--   `w₁` is nonnegative on every triangle. On mixed triangles `d_v ≥ 2` since `x < y` are two
--       distinct neighbors, so `d_v − 1 ≥ 1 > 0`, and `λ_e ≥ 0`.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L230-L234
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L230-L234

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)

theorem PaperI.Split.w1_nonneg (T : Triangle G) : 0 ≤ w1 G T := by sorry
