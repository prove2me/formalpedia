-- Prove2me | Theorems.hex_4e.hex_ea.Thm_GraphRemoval_le_labelledCopyCount_of_deleteFar
-- name    : GraphRemoval.le_labelledCopyCount_of_deleteFar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:27:33.854296+00:00
-- url     : https://prove2.me/theorems/4eea641a-27bf-4d4d-b21f-8d785004874a
-- title:
--   Graph Removal: le labelled Copy Count of delete Far
-- statement:
--   **Graph removal lemma, far form** (Erdős–Frankl–Rödl 1986). For every finite graph `H` and
--   every `ε > 0` there is `δ > 0` such that every finite graph on `n` vertices that is `ε n²`-far from
--   being `H`-free has at least `δ n ^ (card β)` labelled copies of `H`.
--
--   Source: https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/RemovalLib/GraphRemoval.lean#L255-L368
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/RemovalLib/GraphRemoval.lean#L255-L368

module
public import Mathlib
public import Definitions.hex_cf.hex_86.Def_StabilityLib_CliqueRemoval
public import Definitions.hex_36.hex_a7.Def_RemovalLib_GraphRemoval
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open GraphRemoval

theorem GraphRemoval.le_labelledCopyCount_of_deleteFar {β : Type} [Fintype β] (H : SimpleGraph β) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      [DecidableRel G.Adj], G.DeleteFar (fun G' ↦ H.Free G') (ε * (card α ^ 2 : ℕ)) →
        δ * card α ^ card β ≤ G.labelledCopyCount H := by sorry
