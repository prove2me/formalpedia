-- Prove2me | Theorems.hex_5a.hex_69.Thm_PaperI_Split_cover_min_one
-- name    : PaperI.Split.cover_min_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:48:01.510624+00:00
-- url     : https://prove2.me/theorems/5a69b1c2-62f5-46a9-b358-83795570aaef
-- title:
--   Split: cover min one
-- statement:
--   The Split construction uses the cover min one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L1034-L1043
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L1034-L1043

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

theorem PaperI.Split.cover_min_one {x : CliqueEdge G → ℝ} (hx0 : ∀ e, 0 ≤ x e)
    (hcov : ∀ t : CliqueTri G,
      1 ≤ ∑ e ∈ Finset.univ.filter (fun e => edgeMem G (Sum.inl e) (Sum.inl t)), x e)
    (t : CliqueTri G) :
    1 ≤ ∑ e ∈ Finset.univ.filter (fun e => edgeMem G (Sum.inl e) (Sum.inl t)),
        min (x e) 1 := by sorry
