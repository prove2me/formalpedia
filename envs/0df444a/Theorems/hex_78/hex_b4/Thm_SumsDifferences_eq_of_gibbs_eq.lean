-- Prove2me | Theorems.hex_78.hex_b4.Thm_SumsDifferences_eq_of_gibbs_eq
-- name    : SumsDifferences.eq_of_gibbs_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:28:07.68821+00:00
-- url     : https://prove2.me/theorems/78b4f912-c114-439f-8c4e-61df8842865b
-- title:
--   Sums Differences: eq of gibbs eq
-- statement:
--   **Equality case of Gibbs' inequality.**  Under the hypotheses of `entropy_le_of_gibbs`,
--   equality forces `q` to agree with `p` on all of `s`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyEquality.lean#L37-L93
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyEquality.lean#L37-L93

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality
set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SumsDifferences
variable {ι α β γ : Type*}

theorem SumsDifferences.eq_of_gibbs_eq {s : Finset ι} {p q : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq0 : ∀ i ∈ s, 0 ≤ q i) (hq : ∀ i ∈ s, 0 < p i → 0 < q i)
    (hsum : ∑ i ∈ s, q i ≤ ∑ i ∈ s, p i)
    (heq : entropy s p = ∑ i ∈ s, -(p i * Real.log (q i))) :
    ∀ i ∈ s, q i = p i := by sorry
