-- Prove2me | Theorems.hex_5c.hex_32.Thm_SumsDifferences_pushEntropy_nonneg
-- name    : SumsDifferences.pushEntropy_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:57:40.453495+00:00
-- url     : https://prove2.me/theorems/5c323fa3-0f35-4282-a68d-1430cc4c860b
-- title:
--   Sums Differences: push Entropy nonneg
-- statement:
--   The entropy of the law of a random variable is non-negative.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyEquality.lean#L358-L362
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyEquality.lean#L358-L362

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality
set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SumsDifferences
variable {ι α β γ : Type*}
variable [DecidableEq α] [DecidableEq γ]

theorem SumsDifferences.pushEntropy_nonneg {s : Finset ι} {p : ι → ℝ} {f : ι → α}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1) :
    0 ≤ pushEntropy s p f := by sorry
