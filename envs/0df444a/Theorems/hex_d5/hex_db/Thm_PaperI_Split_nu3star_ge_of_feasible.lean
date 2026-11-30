-- Prove2me | Theorems.hex_d5.hex_db.Thm_PaperI_Split_nu3star_ge_of_feasible
-- name    : PaperI.Split.nu3star_ge_of_feasible
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:43:23.230421+00:00
-- url     : https://prove2.me/theorems/d5dbaf6a-c7c2-5607-a818-32d7d182f327
-- title:
--   Split: nu3star ge of feasible
-- statement:
--   The only fact about ν₃* the main theorem uses: any feasible packing bounds it below
--       (`le_csSup`). No LP is solved and no strong duality is invoked.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L121-L123
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L121-L123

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

theorem PaperI.Split.nu3star_ge_of_feasible {w : Triangle G → ℝ} (hw : FeasiblePacking G w) :
    (∑ T, w T) ≤ nu3star G := by sorry
