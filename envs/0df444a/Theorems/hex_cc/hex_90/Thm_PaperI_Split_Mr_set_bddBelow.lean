-- Prove2me | Theorems.hex_cc.hex_90.Thm_PaperI_Split_Mr_set_bddBelow
-- name    : PaperI.Split.Mr_set_bddBelow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:48:06.13225+00:00
-- url     : https://prove2.me/theorems/cc90a29d-9be2-5d99-bc62-dd3dabc838c8
-- title:
--   Split: Mr set bdd Below
-- statement:
--   The Split construction uses the Mr set bdd Below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L1048-L1053
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L1048-L1053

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

theorem PaperI.Split.Mr_set_bddBelow :
    BddBelow {v : ℝ | ∃ x : CliqueEdge G → ℝ, (∀ e, 0 ≤ x e) ∧
      (∀ t : CliqueTri G,
        1 ≤ ∑ e ∈ Finset.univ.filter (fun e => edgeMem G (Sum.inl e) (Sum.inl t)), x e) ∧
      v = ∑ e, residual G e * x e} := by sorry
