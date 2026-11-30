-- Prove2me | Theorems.hex_92.hex_b2.Thm_SumsDifferences_entropy_le_of_gibbs
-- name    : SumsDifferences.entropy_le_of_gibbs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T19:25:17.282801+00:00
-- url     : https://prove2.me/theorems/92b21743-0965-5f3b-9fbd-457834ba3194
-- title:
--   Sums Differences: entropy le of gibbs
-- statement:
--   **Gibbs' inequality**, in the form needed here: if `p` is a law on `s` and `q` is a
--   nonnegative weight function on `s` of total mass at most that of `p`, and `q` is nonzero
--   wherever `p` is, then `∑ -p log p ≤ ∑ -p log q`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/FinEntropy.lean#L46-L67
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/FinEntropy.lean#L46-L67

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SumsDifferences
variable {ι α : Type*}

theorem SumsDifferences.entropy_le_of_gibbs {s : Finset ι} {p q : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq0 : ∀ i ∈ s, 0 ≤ q i) (hq : ∀ i ∈ s, 0 < p i → 0 < q i)
    (hsum : ∑ i ∈ s, q i ≤ ∑ i ∈ s, p i) :
    entropy s p ≤ ∑ i ∈ s, -(p i * Real.log (q i)) := by sorry
