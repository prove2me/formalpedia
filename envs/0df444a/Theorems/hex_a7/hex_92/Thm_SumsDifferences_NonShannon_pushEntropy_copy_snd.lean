-- Prove2me | Theorems.hex_a7.hex_92.Thm_SumsDifferences_NonShannon_pushEntropy_copy_snd
-- name    : SumsDifferences.NonShannon.pushEntropy_copy_snd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:20:29.178851+00:00
-- url     : https://prove2.me/theorems/a792e9dd-d609-49ca-9a94-f28829b040ce
-- title:
--   Non Shannon: push Entropy copy snd
-- statement:
--   Random variables of the second coordinate keep their entropy.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CopyLemma.lean#L141-L150
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CopyLemma.lean#L141-L150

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

theorem SumsDifferences.NonShannon.pushEntropy_copy_snd {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (K : ι → κ)
    [DecidableEq α] (F : ι → α) :
    pushEntropy (copySet s K) (copyW s p K) (fun q => F q.2) = pushEntropy s p F := by sorry
