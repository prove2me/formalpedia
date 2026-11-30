-- Prove2me | Theorems.hex_88.hex_55.Thm_SumsDifferences_pushEntropy_prod
-- name    : SumsDifferences.pushEntropy_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:07:49.997387+00:00
-- url     : https://prove2.me/theorems/8855f3e6-9673-4ce9-9a99-248bb4ad6631
-- title:
--   Sums Differences: push Entropy prod
-- statement:
--   **Additivity of entropy for independent coordinates.**
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyCompute.lean#L113-L148
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyCompute.lean#L113-L148

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι κ α β γ : Type*} [DecidableEq κ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
omit [DecidableEq κ]

theorem SumsDifferences.pushEntropy_prod {s₁ : Finset ι} {s₂ : Finset κ} {p₁ : ι → ℝ} {p₂ : κ → ℝ}
    (h₁ : ∀ i ∈ s₁, 0 ≤ p₁ i) (h₂ : ∀ j ∈ s₂, 0 ≤ p₂ j)
    (hs₁ : ∑ i ∈ s₁, p₁ i = 1) (hs₂ : ∑ j ∈ s₂, p₂ j = 1) (f₁ : ι → α) (f₂ : κ → β) :
    pushEntropy (s₁ ×ˢ s₂) (fun z => p₁ z.1 * p₂ z.2) (fun z => (f₁ z.1, f₂ z.2))
      = pushEntropy s₁ p₁ f₁ + pushEntropy s₂ p₂ f₂ := by sorry
