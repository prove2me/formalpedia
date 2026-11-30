-- Prove2me | Theorems.hex_be.hex_c8.Thm_PaperI_Split_packingValues_bddAbove
-- name    : PaperI.Split.packingValues_bddAbove
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:46:11.142679+00:00
-- url     : https://prove2.me/theorems/bec87923-e5e7-408c-92f4-b5bc5bfa9c53
-- title:
--   Split: packing Values bdd Above
-- statement:
--   The Split construction uses the packing Values bdd Above property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L111-L114
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L111-L114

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

theorem PaperI.Split.packingValues_bddAbove : BddAbove (packingValues G) := by sorry
