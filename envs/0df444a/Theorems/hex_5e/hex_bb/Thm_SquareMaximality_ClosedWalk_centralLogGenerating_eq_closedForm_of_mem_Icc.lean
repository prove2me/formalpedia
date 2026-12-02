-- Prove2me | Theorems.hex_5e.hex_bb.Thm_SquareMaximality_ClosedWalk_centralLogGenerating_eq_closedForm_of_mem_Icc
-- name    : SquareMaximality.ClosedWalk.centralLogGenerating_eq_closedForm_of_mem_Icc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:14:17.107194+00:00
-- url     : https://prove2.me/theorems/5ebbb572-dd6c-53a0-b8e1-8b7e6c57f65e
-- title:
--   Closed Walk: central Log Generating eq closed Form of mem Icc
-- statement:
--   The Closed Walk construction uses the central Log Generating eq closed Form of mem Icc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/EntropySeries.lean#L264-L272
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/EntropySeries.lean#L264-L272

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
open Set MeasureTheory Filter
open scoped Interval Topology

theorem SquareMaximality.ClosedWalk.centralLogGenerating_eq_closedForm_of_mem_Icc {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    centralLogGenerating t = centralLogClosedForm t := by sorry
