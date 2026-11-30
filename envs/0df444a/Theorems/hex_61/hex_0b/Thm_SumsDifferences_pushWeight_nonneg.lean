-- Prove2me | Theorems.hex_61.hex_0b.Thm_SumsDifferences_pushWeight_nonneg
-- name    : SumsDifferences.pushWeight_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T19:25:09.339425+00:00
-- url     : https://prove2.me/theorems/610bfe8f-dcb5-571b-a7cb-60c49a6eff19
-- title:
--   Sums Differences: push Weight nonneg
-- statement:
--   The Sums Differences construction uses the push Weight nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/FinEntropy.lean#L69-L71
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/FinEntropy.lean#L69-L71

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SumsDifferences
variable {ι α : Type*}

theorem SumsDifferences.pushWeight_nonneg [DecidableEq α] {s : Finset ι} {p : ι → ℝ} {f : ι → α}
    (hp : ∀ i ∈ s, 0 ≤ p i) (a : α) : 0 ≤ pushWeight s p f a := by sorry
