-- Prove2me | Theorems.hex_90.hex_6b.Thm_SumsDifferences_NonShannon_copyW_sum
-- name    : SumsDifferences.NonShannon.copyW_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:38:37.525029+00:00
-- url     : https://prove2.me/theorems/906b7cb6-79f0-4e06-890d-c34ed0460774
-- title:
--   Non Shannon: copy W sum
-- statement:
--   The Non Shannon construction uses the copy W sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/MatusInequality.lean#L138-L142
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/MatusInequality.lean#L138-L142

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
omit [Zero G]

theorem SumsDifferences.NonShannon.copyW_sum {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1)
    (K : ι → G × G) : ∑ q ∈ copySet s K, copyW s p K q = 1 := by sorry
