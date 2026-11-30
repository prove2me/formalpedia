-- Prove2me | Theorems.hex_6a.hex_74.Thm_SumsDifferences_shearer_four_cond
-- name    : SumsDifferences.shearer_four_cond
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:44.472448+00:00
-- url     : https://prove2.me/theorems/6a749073-2d08-5ba2-9067-6b116706ddd2
-- title:
--   Sums Differences: shearer four cond
-- statement:
--   The conditional-entropy form of `shearer_four_joint`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CondEntropy.lean#L455-L495
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CondEntropy.lean#L455-L495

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
variable {ζ κ : Type*} [DecidableEq ζ] [DecidableEq κ]

theorem SumsDifferences.shearer_four_cond {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hsum : ∑ i ∈ s, p i = 1) (Y₁ Y₂ Y₃ Y₄ : ι → ζ) (V : ι → κ) :
    3 * condEntropy s p (fun i => (Y₁ i, Y₂ i, Y₃ i, Y₄ i)) V
      ≤ condEntropy s p (fun i => (Y₁ i, Y₂ i, Y₃ i)) V
        + condEntropy s p (fun i => (Y₁ i, Y₂ i, Y₄ i)) V
        + condEntropy s p (fun i => (Y₁ i, Y₃ i, Y₄ i)) V
        + condEntropy s p (fun i => (Y₂ i, Y₃ i, Y₄ i)) V := by sorry
