-- Prove2me | Theorems.hex_5b.hex_0a.Thm_SumDifferenceResults_pair_exponent_bound
-- name    : SumDifferenceResults.pair_exponent_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:16:23.505129+00:00
-- url     : https://prove2.me/theorems/5b0a0abc-9ee1-477c-bfc2-7f6898efadc1
-- title:
--   Sum Difference Results: pair exponent bound
-- statement:
--   The integer pair exponent is at most the universal abelian-group bound.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/Solution.lean#L51-L55
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/Solution.lean#L51-L55

module
public import Definitions.hex_10.hex_d8.Def_SumDifference_ThetaClosedFormBound
public import Definitions.hex_58.hex_1b.Def_SumDifference_Solution
set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumDifferenceResults

theorem SumDifferenceResults.pair_exponent_bound :
    pairExponent ≤ (9451 * Real.exp 1 - 3286) / (5378 * Real.exp 1 + 787) := by sorry
