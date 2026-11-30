-- Prove2me | Theorems.hex_95.hex_71.Thm_SoberonConvexBody_Cells_cell_disjoint
-- name    : SoberonConvexBody.Cells.cell_disjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:56:00.969263+00:00
-- url     : https://prove2.me/theorems/9571a0b1-9402-458b-b25b-475b9d248bc6
-- title:
--   Cells: cell disjoint
-- statement:
--   The cells are pairwise disjoint because `pattern c x` is a function.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Cells.lean#L45-L49
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Cells.lean#L45-L49

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Cells
open Set MeasureTheory
open scoped BigOperators

theorem SoberonConvexBody.Cells.cell_disjoint {c : HyperplaneCfg} {s t : Walsh4.Pattern} (hst : s ≠ t) :
    Disjoint (cell c s) (cell c t) := by sorry
