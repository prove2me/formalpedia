-- Prove2me | Theorems.hex_8a.hex_73.Thm_SquareMaximality_ClosedWalk_summable_evenClosedWordTerm
-- name    : SquareMaximality.ClosedWalk.summable_evenClosedWordTerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:13:15.904158+00:00
-- url     : https://prove2.me/theorems/8a7317e2-fa9e-5215-bb26-52c03ec51510
-- title:
--   Closed Walk: summable even Closed Word Term
-- statement:
--   Absolute convergence of the scalar walk-entropy series.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/EntropySeries.lean#L113-L118
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/EntropySeries.lean#L113-L118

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

theorem SquareMaximality.ClosedWalk.summable_evenClosedWordTerm :
    Summable Boundary.evenClosedWordTerm := by sorry
