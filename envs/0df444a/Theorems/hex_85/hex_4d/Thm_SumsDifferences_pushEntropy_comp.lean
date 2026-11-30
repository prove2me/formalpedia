-- Prove2me | Theorems.hex_85.hex_4d.Thm_SumsDifferences_pushEntropy_comp
-- name    : SumsDifferences.pushEntropy_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:03:00.150821+00:00
-- url     : https://prove2.me/theorems/854dd147-ca63-5433-90c2-2e468f1bf654
-- title:
--   Sums Differences: push Entropy comp
-- statement:
--   `H(ψ ∘ f)` may be computed on the law of `f`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/JointEntropy.lean#L54-L59
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/JointEntropy.lean#L54-L59

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem SumsDifferences.pushEntropy_comp (s : Finset ι) (p : ι → ℝ) (f : ι → α) (ψ : α → γ) :
    pushEntropy s p (fun i => ψ (f i)) = pushEntropy (s.image f) (pushWeight s p f) ψ := by sorry
