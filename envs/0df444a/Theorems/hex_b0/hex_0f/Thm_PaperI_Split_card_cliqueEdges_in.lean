-- Prove2me | Theorems.hex_b0.hex_0f.Thm_PaperI_Split_card_cliqueEdges_in
-- name    : PaperI.Split.card_cliqueEdges_in
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:43:26.81154+00:00
-- url     : https://prove2.me/theorems/b00ffc79-cc5f-4414-bcac-33fa13d8621a
-- title:
--   Split: card clique Edges in
-- statement:
--   Number of clique edges `{i<j}` with both endpoints in a finset `S` equals `C(|S|,2)`.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L143-L157
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L143-L157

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

theorem PaperI.Split.card_cliqueEdges_in (S : Finset (Fin G.p)) :
    (Finset.univ.filter
        (fun e : CliqueEdge G => e.val.1 ∈ S ∧ e.val.2 ∈ S)).card
      = S.card.choose 2 := by sorry
