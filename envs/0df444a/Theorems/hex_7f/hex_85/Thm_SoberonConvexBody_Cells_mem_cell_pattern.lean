-- Prove2me | Theorems.hex_7f.hex_85.Thm_SoberonConvexBody_Cells_mem_cell_pattern
-- name    : SoberonConvexBody.Cells.mem_cell_pattern
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:55:57.086445+00:00
-- url     : https://prove2.me/theorems/7f852d31-4285-486b-a7e1-a8d5ac3d6eb0
-- title:
--   Cells: mem cell pattern
-- statement:
--   Every point belongs to the cell indexed by its own sign pattern.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Cells.lean#L52-L53
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Cells.lean#L52-L53

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Cells
open Set MeasureTheory
open scoped BigOperators

theorem SoberonConvexBody.Cells.mem_cell_pattern (c : HyperplaneCfg) (x : E4) :
    x ∈ cell c (pattern c x) := by sorry
