-- Prove2me | Theorems.hex_5d.hex_31.Thm_PvsNP_bounded_sparse_tape_patch_cardinality
-- name    : PvsNP.bounded_sparse_tape_patch_cardinality
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T17:25:46.910982+00:00
-- url     : https://prove2.me/theorems/5d31e96b-f1e2-5d8d-8bb4-1aebdf363416
-- title:
--   Exact cardinality of bounded sparse tape patches
-- statement:
--   Choose at most a given number of addresses from a finite tape window, then assign one alternative letter to each chosen address. The number of records is the sum over support sizes of the binomial number of supports times the number of alternative assignments.
-- source:
--   Counting finite sparse tape patches with prescribed baseline letters.

import Mathlib

open scoped BigOperators

theorem PvsNP.bounded_sparse_tape_patch_cardinality (width live alphabet : ℕ) :
    let patch := fun slots : ℕ =>
      Σ support : ↥((Finset.univ : Finset (Fin width)).powersetCard slots),
        (↥support.val → Fin alphabet)
    Fintype.card (Σ e : Fin (live + 1), patch e.val) =
      ∑ e : Fin (live + 1), width.choose e.val * alphabet ^ e.val := by sorry
