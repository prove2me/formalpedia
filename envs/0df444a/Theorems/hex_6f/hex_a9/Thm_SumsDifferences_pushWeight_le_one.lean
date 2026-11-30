-- Prove2me | Theorems.hex_6f.hex_a9.Thm_SumsDifferences_pushWeight_le_one
-- name    : SumsDifferences.pushWeight_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:29:49.679212+00:00
-- url     : https://prove2.me/theorems/6fa9a55b-e3c9-4623-9a67-399b6252b702
-- title:
--   Sums Differences: push Weight le one
-- statement:
--   The pushforward weight of a law is at most `1`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyEquality.lean#L349-L355
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyEquality.lean#L349-L355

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

theorem SumsDifferences.pushWeight_le_one {s : Finset ι} {p : ι → ℝ} {f : ι → α}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1) (a : α) :
    pushWeight s p f a ≤ 1 := by sorry
