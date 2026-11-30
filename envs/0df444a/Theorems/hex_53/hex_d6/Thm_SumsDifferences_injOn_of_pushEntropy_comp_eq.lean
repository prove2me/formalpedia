-- Prove2me | Theorems.hex_53.hex_d6.Thm_SumsDifferences_injOn_of_pushEntropy_comp_eq
-- name    : SumsDifferences.injOn_of_pushEntropy_comp_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:02:00.103675+00:00
-- url     : https://prove2.me/theorems/53d64ed9-aca5-59a9-be27-e1a31c5143a7
-- title:
--   Sums Differences: inj On of push Entropy comp eq
-- statement:
--   **Equality case of data processing.**  If `ψ ∘ f` has the same entropy as `f`, then `ψ` is
--   injective on the support of the law of `f`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyEquality.lean#L286-L295
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyEquality.lean#L286-L295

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

theorem SumsDifferences.injOn_of_pushEntropy_comp_eq {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    {f : ι → α} {ψ : α → γ}
    (heq : pushEntropy s p (fun i => ψ (f i)) = pushEntropy s p f) :
    ∀ a ∈ s.image f, ∀ b ∈ s.image f, ψ a = ψ b →
      0 < pushWeight s p f a → 0 < pushWeight s p f b → a = b := by sorry
