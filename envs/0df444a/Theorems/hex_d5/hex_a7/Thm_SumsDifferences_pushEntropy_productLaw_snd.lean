-- Prove2me | Theorems.hex_d5.hex_a7.Thm_SumsDifferences_pushEntropy_productLaw_snd
-- name    : SumsDifferences.pushEntropy_productLaw_snd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:24:48.37764+00:00
-- url     : https://prove2.me/theorems/d5a79a1f-e078-42d8-997d-f9277f85d057
-- title:
--   Sums Differences: push Entropy product Law snd
-- statement:
--   Adding an independent first coordinate does not change the entropy of the second.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ProductLaw.lean#L139-L160
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ProductLaw.lean#L139-L160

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

theorem SumsDifferences.pushEntropy_productLaw_snd [DecidableEq β] {Ω : Finset ι} {Λ : Finset ν}
    {p : ι → ℝ} {r : ν → ℝ} (hp : ∀ i ∈ Ω, 0 ≤ p i) (hr : ∀ j ∈ Λ, 0 ≤ r j)
    (hpsum : ∑ i ∈ Ω, p i = 1) (hrsum : ∑ j ∈ Λ, r j = 1) (g : ν → β) :
    pushEntropy (Ω ×ˢ Λ) (productLaw p r) (fun z => g z.2) = pushEntropy Λ r g := by sorry
