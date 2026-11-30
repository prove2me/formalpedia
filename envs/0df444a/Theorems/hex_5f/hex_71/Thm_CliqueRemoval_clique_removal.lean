-- Prove2me | Theorems.hex_5f.hex_71.Thm_CliqueRemoval_clique_removal
-- name    : CliqueRemoval.clique_removal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:28:13.348004+00:00
-- url     : https://prove2.me/theorems/5f71d146-19c7-46b2-a31f-42afd6bdcdb6
-- title:
--   Clique Removal: clique removal
-- statement:
--   **Clique removal lemma.** For every `r` and `ε > 0` there is `δ > 0` such that every finite
--   graph on `n` vertices with fewer than `δ n^r` cliques of size `r` has a `K_r`-free subgraph
--   obtained by deleting fewer than `ε n²` edges.
--
--   Source: https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/CliqueRemoval.lean#L220-L230
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/CliqueRemoval.lean#L220-L230

module
public import Mathlib
public import Definitions.hex_16.hex_50.Def_StabilityLib_CliqueCounting
public import Definitions.hex_cf.hex_86.Def_StabilityLib_CliqueRemoval
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open CliqueRemoval
variable {α : Type*} [DecidableEq α] [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
  {P : Finpartition (univ : Finset α)}

theorem CliqueRemoval.clique_removal (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      [DecidableRel G.Adj], (#(G.cliqueFinset r) : ℝ) < δ * card α ^ r →
        ∃ G' ≤ G, ∃ _ : DecidableRel G'.Adj,
          (#G.edgeFinset - #G'.edgeFinset : ℝ) < ε * (card α ^ 2 : ℕ) ∧ G'.CliqueFree r := by sorry
