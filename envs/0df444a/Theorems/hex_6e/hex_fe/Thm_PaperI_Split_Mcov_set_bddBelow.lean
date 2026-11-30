-- Prove2me | Theorems.hex_6e.hex_fe.Thm_PaperI_Split_Mcov_set_bddBelow
-- name    : PaperI.Split.Mcov_set_bddBelow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:48:20.343507+00:00
-- url     : https://prove2.me/theorems/6efec030-79db-481b-b66c-ce0eff4df07d
-- title:
--   Split: Mcov set bdd Below
-- statement:
--   The Split construction uses the Mcov set bdd Below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L1058-L1062
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L1058-L1062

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

theorem PaperI.Split.Mcov_set_bddBelow :
    BddBelow {v : ℝ | ∃ z : CliqueEdge G → ℝ, ResidualCover G z ∧
      v = ∑ e, (1 - kappa G e) * z e} := by sorry
