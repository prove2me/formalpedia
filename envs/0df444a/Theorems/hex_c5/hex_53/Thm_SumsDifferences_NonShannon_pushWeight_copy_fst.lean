-- Prove2me | Theorems.hex_c5.hex_53.Thm_SumsDifferences_NonShannon_pushWeight_copy_fst
-- name    : SumsDifferences.NonShannon.pushWeight_copy_fst
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:19:10.917875+00:00
-- url     : https://prove2.me/theorems/c553b1b8-b0a8-4547-8e30-92469f0bdac2
-- title:
--   Non Shannon: push Weight copy fst
-- statement:
--   The Non Shannon construction uses the push Weight copy fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CopyLemma.lean#L116-L120
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CopyLemma.lean#L116-L120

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

theorem SumsDifferences.NonShannon.pushWeight_copy_fst {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (K : ι → κ)
    [DecidableEq α] (F : ι → α) (a : α) :
    pushWeight (copySet s K) (copyW s p K) (fun q => F q.1) a = pushWeight s p F a := by sorry
