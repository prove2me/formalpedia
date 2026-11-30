-- Prove2me | Theorems.hex_6a.hex_ee.Thm_SoberonConvexBody_Cells_sum_cellMass
-- name    : SoberonConvexBody.Cells.sum_cellMass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:54:53.748652+00:00
-- url     : https://prove2.me/theorems/6aee5ebc-645f-5d30-93e5-e9031ec85b43
-- title:
--   Cells: sum cell Mass
-- statement:
--   Finite additivity obtained by integrating the indicator partition.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Cells.lean#L92-L118
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Cells.lean#L92-L118

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Cells
open Set MeasureTheory
open scoped BigOperators

theorem SoberonConvexBody.Cells.sum_cellMass
    (mu : Measure E4) [IsFiniteMeasure mu] (c : HyperplaneCfg) :
    (∑ s : Walsh4.Pattern, cellMass mu c s) = mu.real Set.univ := by sorry
