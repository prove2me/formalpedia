-- Prove2me | Theorems.hex_69.hex_73.Thm_P2M_CliqueRemoval_regularityReduced_edges_card_aux__08829fa9b514
-- name    : P2M_CliqueRemoval_regularityReduced_edges_card_aux__08829fa9b514
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:18:08.616496+00:00
-- url     : https://prove2.me/theorems/6973be1c-6512-5f7d-8ae3-784e6ccebda2
-- title:
--   P2 M Clique Removal regularity Reduced edges card aux  08829fa9b514: P2 M Clique Removal regularity Reduced edges card aux  08829fa9b514
-- statement:
--   Generalisation of `SimpleGraph.regularityReduced_edges_card_aux` to a uniformity parameter
--   `η ≤ ε / 8`.
--
--   Source: https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/CliqueRemoval.lean#L77-L105
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/CliqueRemoval.lean#L77-L105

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

theorem P2M_CliqueRemoval_regularityReduced_edges_card_aux__08829fa9b514 [Nonempty α] {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hηε : η ≤ ε / 8) (hP : P.IsEquipartition)
    (hPε : P.IsUniform G η) (hP' : 4 / ε ≤ #P.parts) :
    (#G.edgeFinset - #(G.regularityReduced P η (ε / 4)).edgeFinset : ℝ)
      < ε * (card α ^ 2 : ℕ) := by sorry

alias «CliqueRemoval».«regularityReduced_edges_card_aux'» := P2M_CliqueRemoval_regularityReduced_edges_card_aux__08829fa9b514
