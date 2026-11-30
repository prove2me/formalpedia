-- Prove2me | Theorems.hex_ae.hex_8f.Thm_SumsDifferences_NonShannon_pushEntropy_copy_ci
-- name    : SumsDifferences.NonShannon.pushEntropy_copy_ci
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:27:46.265696+00:00
-- url     : https://prove2.me/theorems/ae8fdf6b-fa47-4555-a1fa-857543572c79
-- title:
--   Non Shannon: push Entropy copy ci
-- statement:
--   **Conditional independence of the copy**:
--   `H(F ∘ fst, G ∘ snd, K ∘ fst) + H(K) = H(F, K) + H(G, K)`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CopyLemma.lean#L181-L224
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CopyLemma.lean#L181-L224

module
public import Mathlib
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι κ α β : Type*} [DecidableEq κ]

theorem SumsDifferences.NonShannon.pushEntropy_copy_ci {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (K : ι → κ)
    [DecidableEq α] [DecidableEq β] (F : ι → α) (G : ι → β) :
    pushEntropy (copySet s K) (copyW s p K) (fun q => (F q.1, G q.2, K q.1)) + pushEntropy s p K
      = pushEntropy s p (fun i => (F i, K i)) + pushEntropy s p (fun i => (G i, K i)) := by sorry
