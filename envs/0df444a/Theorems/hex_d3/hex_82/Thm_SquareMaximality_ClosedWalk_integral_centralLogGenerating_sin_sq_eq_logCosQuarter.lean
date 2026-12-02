-- Prove2me | Theorems.hex_d3.hex_82.Thm_SquareMaximality_ClosedWalk_integral_centralLogGenerating_sin_sq_eq_logCosQuarter
-- name    : SquareMaximality.ClosedWalk.integral_centralLogGenerating_sin_sq_eq_logCosQuarter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:14:21.691568+00:00
-- url     : https://prove2.me/theorems/d382e023-e60c-5bc9-af23-d534bc728d6a
-- title:
--   Closed Walk: integral central Log Generating sin sq eq log Cos Quarter
-- statement:
--   The generating-function integral is a quarter-period log-cosine
--   integral.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/EntropySeries.lean#L300-L324
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/EntropySeries.lean#L300-L324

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

theorem SquareMaximality.ClosedWalk.integral_centralLogGenerating_sin_sq_eq_logCosQuarter :
    (∫ θ in (0 : ℝ)..Real.pi / 2,
        centralLogGenerating (Real.sin θ ^ 2)) =
      -8 * (∫ u in (0 : ℝ)..Real.pi / 4, Real.log (Real.cos u)) := by sorry
