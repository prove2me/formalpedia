-- Prove2me | Theorems.hex_52.hex_6f.Thm_SumsDifferences_productLaw_sum
-- name    : SumsDifferences.productLaw_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:41:31.040265+00:00
-- url     : https://prove2.me/theorems/526fd0bc-ca64-560a-9b64-fe7e76fd3a10
-- title:
--   Sums Differences: product Law sum
-- statement:
--   The Sums Differences construction uses the product Law sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ProductLaw.lean#L38-L44
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ProductLaw.lean#L38-L44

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

theorem SumsDifferences.productLaw_sum {p : ι → ℝ} {r : ν → ℝ} {Ω : Finset ι} {Λ : Finset ν}
    (hp : ∑ i ∈ Ω, p i = 1) (hr : ∑ j ∈ Λ, r j = 1) :
    ∑ z ∈ Ω ×ˢ Λ, productLaw p r z = 1 := by sorry
