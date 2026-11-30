-- Prove2me | Theorems.hex_7e.hex_82.Thm_SumsDifferences_CoupledForms_Det_of_detCheckP
-- name    : SumsDifferences.CoupledForms.Det_of_detCheckP
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:40:26.238803+00:00
-- url     : https://prove2.me/theorems/7e82cf2f-e657-59be-a9b3-fbe7f580a145
-- title:
--   Coupled Forms: Det of det Check P
-- statement:
--   The Coupled Forms construction uses the Det of det Check P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsNormalForm.lean#L182-L188
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsNormalForm.lean#L182-L188

module
public import Mathlib
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Definitions.hex_5f.hex_5f.Def_SumDifference_LinearFormsNormalForm
set_option autoImplicit true
@[expose] public section
public section
open SumsDifferences
open SumsDifferences.CoupledForms
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem SumsDifferences.CoupledForms.Det_of_detCheckP {Γ : Finset (G × G)}
    (hinj : ∀ q ∈ Γ, ∀ q' ∈ Γ, q.1 - q.2 = q'.1 - q'.2 → q = q')
    {l : List V4} {P : Prep} {f : V4} (h : detCheckP l P f = true) : Det Γ l f := by sorry
