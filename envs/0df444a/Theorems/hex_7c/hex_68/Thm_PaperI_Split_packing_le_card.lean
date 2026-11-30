-- Prove2me | Theorems.hex_7c.hex_68.Thm_PaperI_Split_packing_le_card
-- name    : PaperI.Split.packing_le_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:46:15.638073+00:00
-- url     : https://prove2.me/theorems/7c683f34-ac41-4053-9c48-e4399fd865f6
-- title:
--   Split: packing le card
-- statement:
--   Packing total ≤ number of triangles. A crude bound (each weight ≤ 1) — all that is needed
--       for `BddAbove`; the exact `≤ edgeCount` value is never used downstream.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L105-L109
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L105-L109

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

theorem PaperI.Split.packing_le_card {w : Triangle G → ℝ} (hw : FeasiblePacking G w) :
    (∑ T, w T) ≤ (Fintype.card (Triangle G) : ℝ) := by sorry
