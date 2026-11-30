-- Prove2me | Theorems.hex_4d.hex_49.Thm_SumsDifferences_pushEntropy_comp_le
-- name    : SumsDifferences.pushEntropy_comp_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:03:40.838737+00:00
-- url     : https://prove2.me/theorems/4d491e18-8cd1-466b-b9fd-790456d1205b
-- title:
--   Sums Differences: push Entropy comp le
-- statement:
--   **Data processing**: a function of a random variable has no more entropy.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/JointEntropy.lean#L92-L96
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/JointEntropy.lean#L92-L96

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

theorem SumsDifferences.pushEntropy_comp_le {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (f : ι → α) (ψ : α → γ) :
    pushEntropy s p (fun i => ψ (f i)) ≤ pushEntropy s p f := by sorry
