-- Prove2me | Theorems.hex_84.hex_c3.Thm_SquareMaximality_ClosedWalk_hasSum_centralBinom_mul_pow
-- name    : SquareMaximality.ClosedWalk.hasSum_centralBinom_mul_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:12:48.050013+00:00
-- url     : https://prove2.me/theorems/84c3028c-b7ee-50ba-b024-2d2d7681c7ed
-- title:
--   Closed Walk: has Sum central Binom mul pow
-- statement:
--   The central-binomial generating function on its open disk of convergence.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Series.lean#L178-L198
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Series.lean#L178-L198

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

theorem SquareMaximality.ClosedWalk.hasSum_centralBinom_mul_pow {x : ℝ} (hx : |4 * x| < 1) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) * x ^ n)
      (1 / Real.sqrt (1 - 4 * x)) := by sorry
