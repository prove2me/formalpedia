-- Prove2me | Theorems.hex_55.hex_f6.Thm_PaperI_split_main_cover
-- name    : PaperI.split_main_cover
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:59:33.382313+00:00
-- url     : https://prove2.me/theorems/55f66d25-68ca-407a-8e5f-5a901c98ec12
-- title:
--   Paper I: split main cover
-- statement:
--   **Paper I, Theorem 1.1 (sharp form), cover version, on `SimpleGraph`.**
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L500-L505
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L500-L505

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

theorem PaperI.split_main_cover {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsSplit G) :
    (G.edgeFinset.card : ℝ) - 2 * fracCoverNumber G ≤
      (Fintype.card V : ℝ) ^ 2 / 6 + (Fintype.card V : ℝ) / 2 := by sorry
