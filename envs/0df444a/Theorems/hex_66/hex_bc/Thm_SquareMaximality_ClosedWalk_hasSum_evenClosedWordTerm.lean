-- Prove2me | Theorems.hex_66.hex_bc.Thm_SquareMaximality_ClosedWalk_hasSum_evenClosedWordTerm
-- name    : SquareMaximality.ClosedWalk.hasSum_evenClosedWordTerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:15:12.670151+00:00
-- url     : https://prove2.me/theorems/66bc6465-bfb1-544f-954f-66600006ecbe
-- title:
--   Closed Walk: has Sum even Closed Word Term
-- statement:
--   `HasSum` form required by
--   `Boundary.BoundaryDeterminantSeriesInputs.walkEntropy`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/EntropySeries.lean#L633-L637
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/EntropySeries.lean#L633-L637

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

theorem SquareMaximality.ClosedWalk.hasSum_evenClosedWordTerm :
    HasSum Boundary.evenClosedWordTerm
      (Real.log 4 - squareLatticeEntropy) := by sorry
