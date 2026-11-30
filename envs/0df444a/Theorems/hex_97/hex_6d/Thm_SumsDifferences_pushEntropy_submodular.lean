-- Prove2me | Theorems.hex_97.hex_6d.Thm_SumsDifferences_pushEntropy_submodular
-- name    : SumsDifferences.pushEntropy_submodular
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:24:01.598633+00:00
-- url     : https://prove2.me/theorems/976dd2ff-c8dd-4503-b1c3-674f0b4dcde1
-- title:
--   Sums Differences: push Entropy submodular
-- statement:
--   **Submodularity** of joint entropy: `H(f,g,h) + H(g) ≤ H(f,g) + H(g,h)`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CondEntropy.lean#L253-L274
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CondEntropy.lean#L253-L274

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
variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem SumsDifferences.pushEntropy_submodular {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hsum : ∑ i ∈ s, p i = 1) (f : ι → α) (g : ι → β) (h : ι → γ) :
    pushEntropy s p (fun i => (f i, g i, h i)) + pushEntropy s p g
      ≤ pushEntropy s p (fun i => (f i, g i)) + pushEntropy s p (fun i => (g i, h i)) := by sorry
