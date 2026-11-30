-- Prove2me | Theorems.hex_4c.hex_26.Thm_PaperI_Split_choose3_cast_real
-- name    : PaperI.Split.choose3_cast_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:43:57.500903+00:00
-- url     : https://prove2.me/theorems/4c26ed32-d374-4661-bb20-e862a60e154f
-- title:
--   Split: choose3 cast real
-- statement:
--   The Split construction uses the choose3 cast real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L509-L513
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L509-L513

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

theorem PaperI.Split.choose3_cast_real {n : ℕ} (hn : 2 ≤ n) :
    (Nat.choose n 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by sorry
