-- Prove2me | Theorems.hex_52.hex_7c.Thm_SumsDifferences_NonShannon_HS_empty
-- name    : SumsDifferences.NonShannon.HS_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:03:29.575203+00:00
-- url     : https://prove2.me/theorems/527c0b65-b388-4439-96f1-8c98c9f66207
-- title:
--   Non Shannon: HS empty
-- statement:
--   The Non Shannon construction uses the HS empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/MatusInequality.lean#L67-L76
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/MatusInequality.lean#L67-L76

module
public import Mathlib
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
public import Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι G : Type*} [DecidableEq G] [Zero G]

theorem SumsDifferences.NonShannon.HS_empty {n : ℕ} {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hsum : ∑ i ∈ s, p i = 1) (v : Fin n → ι → G) : HS s p v ∅ = 0 := by sorry
