-- Prove2me | Theorems.hex_c4.hex_0c.Thm_SumsDifferences_pushEntropy_eq_entropy_of_injOn
-- name    : SumsDifferences.pushEntropy_eq_entropy_of_injOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:02:19.022667+00:00
-- url     : https://prove2.me/theorems/c40c7523-a36f-4435-8e17-909ec378b7da
-- title:
--   Sums Differences: push Entropy eq entropy of inj On
-- statement:
--   **Converse of the equality case.**  If every fibre of `ψ` carries at most one atom of
--   positive mass, then merging along `ψ` does not change the entropy.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyEquality.lean#L299-L334
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyEquality.lean#L299-L334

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

theorem SumsDifferences.pushEntropy_eq_entropy_of_injOn {t : Finset ι} {ν : ι → ℝ}
    (hν : ∀ i ∈ t, 0 ≤ ν i) {ψ : ι → α}
    (hinj : ∀ i ∈ t, ∀ j ∈ t, ψ i = ψ j → 0 < ν i → 0 < ν j → i = j) :
    pushEntropy t ν ψ = entropy t ν := by sorry
