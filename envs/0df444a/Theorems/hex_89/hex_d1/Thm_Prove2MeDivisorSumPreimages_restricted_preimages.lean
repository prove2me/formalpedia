-- Prove2me | Theorems.hex_89.hex_d1.Thm_Prove2MeDivisorSumPreimages_restricted_preimages
-- name    : Prove2MeDivisorSumPreimages.restricted_preimages
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:31:09.36997+00:00
-- url     : https://prove2.me/theorems/89d14377-7b0d-5f33-9670-4e9232915aa0
-- title:
--   Preimage theorem for the stated union of dominant, small-cofactor and third-prime families
-- statement:
--   For every target set of natural density zero, the inputs in the union of the dominant two-prime family, the stated logarithmic small-cofactor region below the square root, and the stated third-prime family have density zero when their proper-divisor sum lies in the target. [Small-cofactor proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-granville-pomerance-spiro/SMALL-COFACTOR.md) · [Third-prime proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-granville-pomerance-spiro/THIRD-PRIME.md) [Original source](https://math.dartmouth.edu/~carlp/iterate.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-granville-pomerance-spiro/PROOF.md)
-- source:
--   Erdős–Granville–Pomerance–Spiro, Conjecture 4, and Erdős Problem 955, https://math.dartmouth.edu/~carlp/iterate.pdf

import Definitions.hex_70.hex_d1.Def_Prove2MeDivisorSumPreimages

open Prove2MeDivisorSumPreimages

open scoped BigOperators

theorem Prove2MeDivisorSumPreimages.restricted_preimages (A : Set ℕ) (hA : Density A 0) :
    Density {n | (Dominant n ∨ SmallCofactor n ∨ ThirdPrime n) ∧ aliquot n ∈ A} 0 := by sorry
