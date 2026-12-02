-- Prove2me | Theorems.hex_4f.hex_73.Thm_SquareMaximality_ClosedWalk_hasSum_evenClosedWordTerm_kernelIntegral
-- name    : SquareMaximality.ClosedWalk.hasSum_evenClosedWordTerm_kernelIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:19:21.970157+00:00
-- url     : https://prove2.me/theorems/4f7330db-c301-5111-9b13-40d8b327479d
-- title:
--   Closed Walk: has Sum even Closed Word Term kernel Integral
-- statement:
--   Equivalent kernel-integral spelling, using the independently formalized
--   rectangle entropy evaluation.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/EntropySeries.lean#L641-L645
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/EntropySeries.lean#L641-L645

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

theorem SquareMaximality.ClosedWalk.hasSum_evenClosedWordTerm_kernelIntegral :
    HasSum Boundary.evenClosedWordTerm
      (Real.log 4 - Rectangle.Trapezoid.kernelIntegral) := by sorry
