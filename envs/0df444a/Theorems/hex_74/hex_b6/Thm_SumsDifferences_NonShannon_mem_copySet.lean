-- Prove2me | Theorems.hex_74.hex_b6.Thm_SumsDifferences_NonShannon_mem_copySet
-- name    : SumsDifferences.NonShannon.mem_copySet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:43:22.964128+00:00
-- url     : https://prove2.me/theorems/74b66f6b-3866-4c7c-a30a-cd78accaca2a
-- title:
--   Non Shannon: mem copy Set
-- statement:
--   The Non Shannon construction uses the mem copy Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CopyLemma.lean#L43-L45
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CopyLemma.lean#L43-L45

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

theorem SumsDifferences.NonShannon.mem_copySet {s : Finset ι} {K : ι → κ} {q : ι × ι} :
    q ∈ copySet s K ↔ q.1 ∈ s ∧ q.2 ∈ s ∧ K q.1 = K q.2 := by sorry
