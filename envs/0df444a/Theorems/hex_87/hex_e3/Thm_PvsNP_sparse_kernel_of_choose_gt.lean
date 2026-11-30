-- Prove2me | Theorems.hex_87.hex_e3.Thm_PvsNP_sparse_kernel_of_choose_gt
-- name    : PvsNP.sparse_kernel_of_choose_gt
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T10:44:50.174461+00:00
-- url     : https://prove2.me/theorems/87e35835-f4a1-44e5-a657-9f70fcb30403
-- title:
--   A sparse collision vector for a finite linear checkpoint
-- statement:
--   For bit masks on a finite position set, let a digest take values in a finite additive group and send symmetric difference to subtraction. If there are more masks of the selected weight than digest values, there is a nonempty kernel mask supported on the position set with weight at most twice the selected weight.
-- source:
--   One-head movement and replay in PvsNPSparseCheckpointKernel.lean.

import Mathlib

set_option autoImplicit false

open scoped symmDiff

theorem PvsNP.sparse_kernel_of_choose_gt {I Tag : Type} [DecidableEq I] [Fintype Tag]
    [AddCommGroup Tag] (positions : Finset I) (radius : ℕ) (digest : Finset I → Tag)
    (linear : ∀ a b, digest (a ∆ b) = digest a - digest b)
    (large : Fintype.card Tag < positions.card.choose radius) :
    ∃ pattern : Finset I, pattern.Nonempty ∧ pattern ⊆ positions ∧
      pattern.card ≤ 2 * radius ∧ digest pattern = 0 := by sorry
