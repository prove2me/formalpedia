-- Prove2me | Theorems.hex_c3.hex_d7.Thm_SumsDifferences_CoupledForms_lookup_zip_map
-- name    : SumsDifferences.CoupledForms.lookup_zip_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:44:33.70657+00:00
-- url     : https://prove2.me/theorems/c3d77d8e-f2e7-46c4-954b-cbac9fe44c9e
-- title:
--   Coupled Forms: lookup zip map
-- statement:
--   The Coupled Forms construction uses the lookup zip map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L366-L376
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L366-L376

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
omit [DecidableEq G]

theorem SumsDifferences.CoupledForms.lookup_zip_map {α : Type*} [DecidableEq α] (L : List α) (g : α → G) {j : α} (hj : j ∈ L) :
    ((L.zip (L.map g)).lookup j).getD 0 = g j := by sorry
