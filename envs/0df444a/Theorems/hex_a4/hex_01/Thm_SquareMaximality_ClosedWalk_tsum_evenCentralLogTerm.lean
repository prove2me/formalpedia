-- Prove2me | Theorems.hex_a4.hex_01.Thm_SquareMaximality_ClosedWalk_tsum_evenCentralLogTerm
-- name    : SquareMaximality.ClosedWalk.tsum_evenCentralLogTerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:12:26.718704+00:00
-- url     : https://prove2.me/theorems/a401aade-8668-5d67-b5b6-229dfbda7b45
-- title:
--   Closed Walk: tsum even Central Log Term
-- statement:
--   Final endpoint identity:
--   `sum_{a ≥ 1} choose(4a,2a) / (2a 4^(2a)) = log(4/(1+√2))`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Series.lean#L530-L534
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Series.lean#L530-L534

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

theorem SquareMaximality.ClosedWalk.tsum_evenCentralLogTerm :
    (∑' a : ℕ, evenCentralLogTerm a) = Real.log (4 / (1 + Real.sqrt 2)) := by sorry
