-- Prove2me | Theorems.hex_59.hex_f0.Thm_SquareMaximality_ClosedWalk_integral_centralLogGenerating_sin_sq_eq_tsum
-- name    : SquareMaximality.ClosedWalk.integral_centralLogGenerating_sin_sq_eq_tsum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:14:11.58562+00:00
-- url     : https://prove2.me/theorems/59f07004-2820-5e3d-808b-87cabb1dc162
-- title:
--   Closed Walk: integral central Log Generating sin sq eq tsum
-- statement:
--   Exact reduction of the squared central-binomial series to the public
--   one-variable logarithmic generating function.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/EntropySeries.lean#L231-L255
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/EntropySeries.lean#L231-L255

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

theorem SquareMaximality.ClosedWalk.integral_centralLogGenerating_sin_sq_eq_tsum :
    (∫ θ in (0 : ℝ)..Real.pi / 2,
        centralLogGenerating (Real.sin θ ^ 2)) =
      Real.pi * (∑' n : ℕ, Boundary.evenClosedWordTerm n) := by sorry
