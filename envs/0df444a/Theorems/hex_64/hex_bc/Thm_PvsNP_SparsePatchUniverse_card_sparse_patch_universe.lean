-- Prove2me | Theorems.hex_64.hex_bc.Thm_PvsNP_SparsePatchUniverse_card_sparse_patch_universe
-- name    : PvsNP.SparsePatchUniverse.card_sparse_patch_universe
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T16:51:02.484561+00:00
-- url     : https://prove2.me/theorems/64bcdf47-d5dd-532c-a527-c9fadc88219e
-- title:
--   Counting tables with at most m changed positions
-- statement:
--   Let I and A be finite sets and fix a table from I to A. Among all tables from I to A, the number that differ from the fixed table at at most m positions is at most (1 + |I| · |A|)^m. A symbol in A can itself be a whole block of bits.
-- source:
--   A fixed-length positional edit code for the ambient input set used in randomized local replay.

import Mathlib
set_option autoImplicit false

theorem PvsNP.SparsePatchUniverse.card_sparse_patch_universe {Index Symbol : Type} [DecidableEq Index] [Fintype Index] [Fintype Symbol]
    [DecidableEq Symbol] (base : Index → Symbol) (m : ℕ) :
    Nat.card {table : Index → Symbol //
      (Finset.univ.filter (fun i => table i ≠ base i)).card ≤ m} ≤
      (Fintype.card Index * Fintype.card Symbol + 1)^m := by sorry
