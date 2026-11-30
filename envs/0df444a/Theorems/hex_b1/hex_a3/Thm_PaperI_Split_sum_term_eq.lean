-- Prove2me | Theorems.hex_b1.hex_a3.Thm_PaperI_Split_sum_term_eq
-- name    : PaperI.Split.sum_term_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:46:25.802306+00:00
-- url     : https://prove2.me/theorems/b1a3ef28-7f8f-4fa8-a222-8dd2980b94f6
-- title:
--   Split: sum term eq
-- statement:
--   Arithmetic collapse: `C(d,2)/(d−1) = d/2` for `d ≥ 2`, `= 0` for `d < 2`.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L171-L180
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L171-L180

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

theorem PaperI.Split.sum_term_eq :
    (∑ v : G.ι, (((G.N v).card.choose 2 : ℝ) / (((G.N v).card : ℝ) - 1)))
      = (bge2 G : ℝ) / 2 := by sorry
