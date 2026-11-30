-- Prove2me | Theorems.hex_73.hex_64.Thm_PaperI_Split_card_triIn_through_edge
-- name    : PaperI.Split.card_triIn_through_edge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:47:06.65519+00:00
-- url     : https://prove2.me/theorems/7364faed-ddbc-50a9-ad34-4fc6c704b026
-- title:
--   Split: card tri In through edge
-- statement:
--   The Split construction uses the card tri In through edge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L537-L562
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L537-L562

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

theorem PaperI.Split.card_triIn_through_edge (S : Finset (Fin G.p)) (e : CliqueEdge G)
    (he : e.val.1 ∈ S ∧ e.val.2 ∈ S) :
    (Finset.univ.filter (fun t : CliqueTri G =>
        edgeMem G (Sum.inl e) (Sum.inl t) ∧
          (t.val.1 ∈ S ∧ t.val.2.1 ∈ S ∧ t.val.2.2 ∈ S))).card = S.card - 2 := by sorry
