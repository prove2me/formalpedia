-- Prove2me | Theorems.hex_ae.hex_49.Thm_SumsDifferences_sum_pushWeight
-- name    : SumsDifferences.sum_pushWeight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T19:25:59.090993+00:00
-- url     : https://prove2.me/theorems/ae49baa9-31f6-4789-83e7-da9c6069b433
-- title:
--   Sums Differences: sum push Weight
-- statement:
--   The pushforward of a law is a law.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/FinEntropy.lean#L74-L76
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/FinEntropy.lean#L74-L76

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SumsDifferences
variable {ι α : Type*}

theorem SumsDifferences.sum_pushWeight [DecidableEq α] (s : Finset ι) (p : ι → ℝ) (f : ι → α) :
    ∑ a ∈ s.image f, pushWeight s p f a = ∑ i ∈ s, p i := by sorry
