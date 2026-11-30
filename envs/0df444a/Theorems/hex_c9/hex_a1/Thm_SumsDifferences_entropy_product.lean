-- Prove2me | Theorems.hex_c9.hex_a1.Thm_SumsDifferences_entropy_product
-- name    : SumsDifferences.entropy_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:05:27.169531+00:00
-- url     : https://prove2.me/theorems/c9a1bc0c-de2f-5b9b-82ea-83614ed87611
-- title:
--   Sums Differences: entropy product
-- statement:
--   The entropy of a product weight function is the sum of the entropies.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ProductLaw.lean#L61-L84
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ProductLaw.lean#L61-L84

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

theorem SumsDifferences.entropy_product {S : Finset α} {T : Finset β} {a : α → ℝ} {b : β → ℝ}
    (ha : ∀ x ∈ S, 0 ≤ a x) (hb : ∀ y ∈ T, 0 ≤ b y) (hasum : ∑ x ∈ S, a x = 1)
    (hbsum : ∑ y ∈ T, b y = 1) :
    entropy (S ×ˢ T) (fun z => a z.1 * b z.2) = entropy S a + entropy T b := by sorry
