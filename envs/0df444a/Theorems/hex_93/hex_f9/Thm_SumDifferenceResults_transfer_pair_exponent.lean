-- Prove2me | Theorems.hex_93.hex_f9.Thm_SumDifferenceResults_transfer_pair_exponent
-- name    : SumDifferenceResults.transfer_pair_exponent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:15:49.859414+00:00
-- url     : https://prove2.me/theorems/93f9dd6c-e7bd-473d-8a45-02decb1fb6eb
-- title:
--   Sum Difference Results: transfer pair exponent
-- statement:
--   Theorem 2.2, second assertion: transfer at the infimum of the exponents.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/Solution.lean#L46-L48
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/Solution.lean#L46-L48

module
public import Definitions.hex_10.hex_d8.Def_SumDifference_ThetaClosedFormBound
public import Definitions.hex_58.hex_1b.Def_SumDifference_Solution
set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumDifferenceResults

theorem SumDifferenceResults.transfer_pair_exponent : theta ≤ 2 - 1 / pairExponent := by sorry
