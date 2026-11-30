-- Prove2me | Theorems.hex_50.hex_9e.Thm_P2M_CliqueRemoval_unreduced_edges_subset__7cb865f3cd9d
-- name    : P2M_CliqueRemoval_unreduced_edges_subset__7cb865f3cd9d
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:18:22.824354+00:00
-- url     : https://prove2.me/theorems/509ef673-adb7-50c3-8971-e27f7a77abc0
-- title:
--   P2 M Clique Removal unreduced edges subset  7cb865f3cd9d: P2 M Clique Removal unreduced edges subset  7cb865f3cd9d
-- statement:
--   Generalisation of `SimpleGraph.unreduced_edges_subset` to arbitrary parameters.
--
--   Source: https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/CliqueRemoval.lean#L57-L73
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/CliqueRemoval.lean#L57-L73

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

theorem P2M_CliqueRemoval_unreduced_edges_subset__7cb865f3cd9d {η δ : ℝ} :
    (univ ×ˢ univ).filter (fun (x, y) ↦ G.Adj x y ∧ ¬ (G.regularityReduced P η δ).Adj x y) ⊆
      (P.nonUniforms G η).biUnion (fun (U, V) ↦ U ×ˢ V) ∪ P.parts.biUnion offDiag ∪
        (P.sparsePairs G δ).biUnion fun (U, V) ↦ G.interedges U V := by sorry

alias «CliqueRemoval».«unreduced_edges_subset'» := P2M_CliqueRemoval_unreduced_edges_subset__7cb865f3cd9d
