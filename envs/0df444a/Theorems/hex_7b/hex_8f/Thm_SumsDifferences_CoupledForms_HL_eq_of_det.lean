-- Prove2me | Theorems.hex_7b.hex_8f.Thm_SumsDifferences_CoupledForms_HL_eq_of_det
-- name    : SumsDifferences.CoupledForms.HL_eq_of_det
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:34:11.04243+00:00
-- url     : https://prove2.me/theorems/7b8f7407-8101-4761-ad79-bee04fe78984
-- title:
--   Coupled Forms: HL eq of det
-- statement:
--   **Mutual determination**: equal joint entropies.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L104-L117
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L104-L117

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

theorem SumsDifferences.CoupledForms.HL_eq_of_det {Γ : Finset (G × G)} {l₁ l₂ : List V4}
    (h₁₂ : ∀ f ∈ l₂, Det Γ l₁ f) (h₂₁ : ∀ f ∈ l₁, Det Γ l₂ f) : HL Γ l₁ = HL Γ l₂ := by sorry
