-- Prove2me | Theorems.hex_61.hex_ac.Thm_SumDifferenceResults_theta_bound
-- name    : SumDifferenceResults.theta_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:15:57.797288+00:00
-- url     : https://prove2.me/theorems/61ac27c6-f6f4-566a-8a6a-9c9c0b0dae4e
-- title:
--   Sum Difference Results: theta bound
-- statement:
--   Corollary 2.3: the explicit upper bound for the admissibility exponent.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/Solution.lean#L58-L62
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/Solution.lean#L58-L62

module
public import Definitions.hex_10.hex_d8.Def_SumDifference_ThetaClosedFormBound
public import Definitions.hex_58.hex_1b.Def_SumDifference_Solution
set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumDifferenceResults

theorem SumDifferenceResults.theta_bound :
    theta ≤ (13524 * Real.exp 1 - 7359) / (9451 * Real.exp 1 - 3286) := by sorry
