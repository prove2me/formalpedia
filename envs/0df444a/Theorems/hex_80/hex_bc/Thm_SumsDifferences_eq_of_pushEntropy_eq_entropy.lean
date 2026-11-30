-- Prove2me | Theorems.hex_80.hex_bc.Thm_SumsDifferences_eq_of_pushEntropy_eq_entropy
-- name    : SumsDifferences.eq_of_pushEntropy_eq_entropy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:28:18.706474+00:00
-- url     : https://prove2.me/theorems/80bc921c-a29c-5af6-8538-41de2318843f
-- title:
--   Sums Differences: eq of push Entropy eq entropy
-- statement:
--   **Equality case of `pushEntropy_le_entropy`.**  If merging the atoms of `ν` along `ψ` does
--   not decrease the entropy, then every fibre of `ψ` contains at most one atom of positive mass.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyEquality.lean#L209-L282
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyEquality.lean#L209-L282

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
variable [DecidableEq α] [DecidableEq γ]

theorem SumsDifferences.eq_of_pushEntropy_eq_entropy {t : Finset ι} {ν : ι → ℝ}
    (hν : ∀ i ∈ t, 0 ≤ ν i) {ψ : ι → α} (heq : pushEntropy t ν ψ = entropy t ν) :
    ∀ i ∈ t, ∀ j ∈ t, ψ i = ψ j → 0 < ν i → 0 < ν j → i = j := by sorry
