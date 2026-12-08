-- Prove2me | Theorems.hex_55.hex_37.Thm_Prove2MeNonmixedGapDensity_gap_density_formula
-- name    : Prove2MeNonmixedGapDensity.gap_density_formula
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:55.041126+00:00
-- url     : https://prove2.me/theorems/5537f4e5-6a65-5f09-aea1-03f7ad6255cb
-- title:
--   Both packing and circle densities for all gap lengths
-- statement:
--   For positive integers a,b,k,m, divide a and b by their greatest common divisor. Put s=k+m+1 and write a−b=sd+r for the reduced a,b, with 0≤r<s. Then both the supremum of packing upper densities and the circle-rotation bound are 1/s if r=0, (b+kd)/(ka+(m+1)b) if 1≤r≤m, and (a−m(d+1))/((k+1)a+mb) otherwise. [Original source](https://arxiv.org/abs/2407.01101) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/nonmixed-gap-packing/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/nonmixed-gap-packing/LEAN.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/NonmixedGapGeneral.lean)
-- source:
--   Natalchenko and Sagdeev, Packing Density of Sets With Only Two Nonmixed Gaps, tightness following Theorem 2 and the circle question in §4, https://arxiv.org/abs/2407.01101

import Definitions.hex_ed.hex_38.Def_Prove2MeNonmixedGapDensity

open Prove2MeNonmixedGapDensity

open scoped BigOperators

theorem Prove2MeNonmixedGapDensity.gap_density_formula (a b k m : ℕ) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hm : 0 < m) :
    let D := differences a b k m
    let value := predicted (a / Nat.gcd a b) (b / Nat.gcd a b) k m
    packingDensity D = value ∧ circleDensity D = value := by sorry
