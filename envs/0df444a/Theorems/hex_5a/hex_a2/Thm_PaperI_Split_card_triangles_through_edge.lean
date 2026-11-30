-- Prove2me | Theorems.hex_5a.hex_a2.Thm_PaperI_Split_card_triangles_through_edge
-- name    : PaperI.Split.card_triangles_through_edge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:47:50.94334+00:00
-- url     : https://prove2.me/theorems/5aa2608e-69a3-5bc1-9fbe-34d6e152c49d
-- title:
--   Split: card triangles through edge
-- statement:
--   The Split construction uses the card triangles through edge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L886-L918
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L886-L918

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

theorem PaperI.Split.card_triangles_through_edge (e : CliqueEdge G) :
    (Finset.univ.filter (fun T : CliqueTri G => edgeMem G (Sum.inl e) (Sum.inl T))).card
      = G.p - 2 := by sorry
