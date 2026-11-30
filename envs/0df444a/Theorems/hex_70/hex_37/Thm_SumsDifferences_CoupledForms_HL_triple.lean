-- Prove2me | Theorems.hex_70.hex_37.Thm_SumsDifferences_CoupledForms_HL_triple
-- name    : SumsDifferences.CoupledForms.HL_triple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:18:25.922251+00:00
-- url     : https://prove2.me/theorems/70374612-7195-4889-a8aa-5426d376a7d2
-- title:
--   Coupled Forms: HL triple
-- statement:
--   The Coupled Forms construction uses the HL triple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L183-L195
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L183-L195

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

theorem SumsDifferences.CoupledForms.HL_triple (Γ : Finset (G × G)) (l₁ l₂ l₃ : List V4) :
    pushEntropy (Γ ×ˢ Γ) (pw Γ) (fun q => (l₁.map fun c => form c q, l₂.map fun c => form c q,
      l₃.map fun c => form c q)) = HL Γ (l₁ ++ l₂ ++ l₃) := by sorry
