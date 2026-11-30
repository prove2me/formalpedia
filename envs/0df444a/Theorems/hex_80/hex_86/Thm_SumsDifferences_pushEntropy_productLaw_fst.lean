-- Prove2me | Theorems.hex_80.hex_86.Thm_SumsDifferences_pushEntropy_productLaw_fst
-- name    : SumsDifferences.pushEntropy_productLaw_fst
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:43:23.028553+00:00
-- url     : https://prove2.me/theorems/808686ce-ab0d-4343-9a24-0f995f5cb79e
-- title:
--   Sums Differences: push Entropy product Law fst
-- statement:
--   Adding an independent second coordinate does not change the entropy of the first.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ProductLaw.lean#L115-L136
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ProductLaw.lean#L115-L136

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι ν α β γ : Type*}

theorem SumsDifferences.pushEntropy_productLaw_fst [DecidableEq α] {Ω : Finset ι} {Λ : Finset ν}
    {p : ι → ℝ} {r : ν → ℝ} (hp : ∀ i ∈ Ω, 0 ≤ p i) (hr : ∀ j ∈ Λ, 0 ≤ r j)
    (hpsum : ∑ i ∈ Ω, p i = 1) (hrsum : ∑ j ∈ Λ, r j = 1) (f : ι → α) :
    pushEntropy (Ω ×ˢ Λ) (productLaw p r) (fun z => f z.1) = pushEntropy Ω p f := by sorry
