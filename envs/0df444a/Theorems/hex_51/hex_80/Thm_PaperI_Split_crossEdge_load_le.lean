-- Prove2me | Theorems.hex_51.hex_80.Thm_PaperI_Split_crossEdge_load_le
-- name    : PaperI.Split.crossEdge_load_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:43:46.277692+00:00
-- url     : https://prove2.me/theorems/51800b1f-8064-4ee4-9218-bd8bc3f85042
-- title:
--   Split: cross Edge load le
-- statement:
--   The Split construction uses the cross Edge load le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L266-L301
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L266-L301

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

theorem PaperI.Split.crossEdge_load_le (e : {e : G.ι × Fin G.p // e.2 ∈ G.N e.1}) :
    (∑ T ∈ Finset.univ.filter (fun T => edgeMem G (Sum.inr e) T), w1 G T) ≤ 1 := by sorry
