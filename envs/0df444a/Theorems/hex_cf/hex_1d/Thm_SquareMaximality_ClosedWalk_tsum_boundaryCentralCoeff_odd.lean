-- Prove2me | Theorems.hex_cf.hex_1d.Thm_SquareMaximality_ClosedWalk_tsum_boundaryCentralCoeff_odd
-- name    : SquareMaximality.ClosedWalk.tsum_boundaryCentralCoeff_odd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:12:53.249899+00:00
-- url     : https://prove2.me/theorems/cf1d689a-ac4b-5f01-b418-2ef0187616a2
-- title:
--   Closed Walk: tsum boundary Central Coeff odd
-- statement:
--   The odd-indexed half of the boundary series is the average of its
--   unsigned and alternating endpoint values.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Series.lean#L455-L480
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Series.lean#L455-L480

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
set_option autoImplicit true
open SquareMaximality
open SquareMaximality.ClosedWalk
open Filter Finset
open scoped Topology

theorem SquareMaximality.ClosedWalk.tsum_boundaryCentralCoeff_odd :
    (∑' n : ℕ, boundaryCentralCoeff (2 * n + 1)) =
      (centralLogClosedForm 1 + centralLogClosedForm (-1)) / 2 := by sorry
