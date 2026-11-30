-- Prove2me | Theorems.hex_83.hex_1e.Thm_PaperI_split_main
-- name    : PaperI.split_main
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:44:34.645883+00:00
-- url     : https://prove2.me/theorems/831ee837-e820-544f-a1bc-35105eb36a82
-- title:
--   Paper I: split main
-- statement:
--   **Paper I, Theorem 1.1 (sharp form), on `SimpleGraph`.**
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L486-L497
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L486-L497

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset

theorem PaperI.split_main {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsSplit G) :
    (G.edgeFinset.card : ℝ) - 2 * fracPackingNumber G ≤
      (Fintype.card V : ℝ) ^ 2 / 6 + (Fintype.card V : ℝ) / 2 := by sorry
