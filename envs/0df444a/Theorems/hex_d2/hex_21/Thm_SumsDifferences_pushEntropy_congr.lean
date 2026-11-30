-- Prove2me | Theorems.hex_d2.hex_21.Thm_SumsDifferences_pushEntropy_congr
-- name    : SumsDifferences.pushEntropy_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:46:38.951802+00:00
-- url     : https://prove2.me/theorems/d221caf7-7736-5489-bca6-c13d75f8982a
-- title:
--   Sums Differences: push Entropy congr
-- statement:
--   `pushEntropy` depends only on the values of the random variable on `s`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CondEntropy.lean#L75-L85
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CondEntropy.lean#L75-L85

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι α β γ δ : Type*}

theorem SumsDifferences.pushEntropy_congr [DecidableEq α] {s : Finset ι} {p : ι → ℝ} {f g : ι → α}
    (h : ∀ i ∈ s, f i = g i) : pushEntropy s p f = pushEntropy s p g := by sorry
