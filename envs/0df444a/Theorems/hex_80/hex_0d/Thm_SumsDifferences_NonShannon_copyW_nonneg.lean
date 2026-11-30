-- Prove2me | Theorems.hex_80.hex_0d.Thm_SumsDifferences_NonShannon_copyW_nonneg
-- name    : SumsDifferences.NonShannon.copyW_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:47:50.355293+00:00
-- url     : https://prove2.me/theorems/800ddb84-b2d7-50e5-a169-0eba5313100d
-- title:
--   Non Shannon: copy W nonneg
-- statement:
--   The Non Shannon construction uses the copy W nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CopyLemma.lean#L47-L50
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CopyLemma.lean#L47-L50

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

theorem SumsDifferences.NonShannon.copyW_nonneg {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (K : ι → κ)
    {q : ι × ι} (hq : q ∈ copySet s K) : 0 ≤ copyW s p K q := by sorry
