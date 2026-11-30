-- Prove2me | Theorems.hex_bc.hex_ce.Thm_SumsDifferences_CoupledForms_HL_pair
-- name    : SumsDifferences.CoupledForms.HL_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:33:13.58005+00:00
-- url     : https://prove2.me/theorems/bccecf85-93cd-538a-8ce1-c66a6a3da36e
-- title:
--   Coupled Forms: HL pair
-- statement:
--   The Coupled Forms construction uses the HL pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L171-L181
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L171-L181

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

theorem SumsDifferences.CoupledForms.HL_pair (Γ : Finset (G × G)) (l₁ l₂ : List V4) :
    pushEntropy (Γ ×ˢ Γ) (pw Γ) (fun q => (l₁.map fun c => form c q, l₂.map fun c => form c q))
      = HL Γ (l₁ ++ l₂) := by sorry
