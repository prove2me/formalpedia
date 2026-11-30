-- Prove2me | Theorems.hex_57.hex_80.Thm_PaperI_Split_sum_y_total
-- name    : PaperI.Split.sum_y_total
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:47:20.099752+00:00
-- url     : https://prove2.me/theorems/57807caf-0e55-5e88-9c45-69883b63ab15
-- title:
--   Split: sum y total
-- statement:
--   The Split construction uses the sum y total property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L646-L656
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L646-L656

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

theorem PaperI.Split.sum_y_total (S : Finset (Fin G.p)) (α γ : ℝ) :
    (∑ t : CliqueTri G, (if (t.val.1 ∈ S ∧ t.val.2.1 ∈ S ∧ t.val.2.2 ∈ S) then α else γ))
      = α * (S.card.choose 3 : ℝ) + γ * ((G.p.choose 3 : ℝ) - (S.card.choose 3 : ℝ)) := by sorry
