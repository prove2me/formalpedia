-- Prove2me | Theorems.hex_a7.hex_27.Thm_SumsDifferences_pushEntropy_id_eq_entropy
-- name    : SumsDifferences.pushEntropy_id_eq_entropy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:02:48.908943+00:00
-- url     : https://prove2.me/theorems/a727aeb7-7fd4-5e3c-8187-cee87cba81af
-- title:
--   Sums Differences: push Entropy id eq entropy
-- statement:
--   The entropy of the law of the identity is the entropy of the law.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyEquality.lean#L337-L344
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyEquality.lean#L337-L344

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

theorem SumsDifferences.pushEntropy_id_eq_entropy [DecidableEq ι] (t : Finset ι) (ν : ι → ℝ) :
    pushEntropy t ν (fun x => x) = entropy t ν := by sorry
