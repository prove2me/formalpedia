-- Prove2me | Theorems.hex_c2.hex_99.Thm_SumsDifferences_pushEntropy_relabel
-- name    : SumsDifferences.pushEntropy_relabel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:07:35.840326+00:00
-- url     : https://prove2.me/theorems/c2995481-3b8d-43c5-b60c-1a4b94f9ae8d
-- title:
--   Sums Differences: push Entropy relabel
-- statement:
--   If `ψ` is injective on the range of `f`, then `ψ ∘ f` has the same law as `f` up to
--   relabelling, hence the same entropy.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyCompute.lean#L61-L80
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyCompute.lean#L61-L80

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι κ α β γ : Type*} [DecidableEq κ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
omit [DecidableEq κ]

theorem SumsDifferences.pushEntropy_relabel {s : Finset ι} {p : ι → ℝ} {f : ι → α} {ψ : α → γ}
    (hψ : Set.InjOn ψ (s.image f)) :
    pushEntropy s p (fun i => ψ (f i)) = pushEntropy s p f := by sorry
