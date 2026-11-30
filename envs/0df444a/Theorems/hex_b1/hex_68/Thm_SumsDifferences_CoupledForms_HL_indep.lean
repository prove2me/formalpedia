-- Prove2me | Theorems.hex_b1.hex_68.Thm_SumsDifferences_CoupledForms_HL_indep
-- name    : SumsDifferences.CoupledForms.HL_indep
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:55:55.119353+00:00
-- url     : https://prove2.me/theorems/b168c291-4938-54fb-abbb-53ba62d47bf7
-- title:
--   Coupled Forms: HL indep
-- statement:
--   Independence of the two pairs: `H(F(pair 1), F'(pair 2)) = H(F) + H(F')` for forms supported
--   on one pair each.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L318-L344
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L318-L344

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

theorem SumsDifferences.CoupledForms.HL_indep {Γ : Finset (G × G)} (hΓ : Γ.Nonempty) (l₁ l₂ : List V4)
    (h₁ : ∀ c ∈ l₁, c.2.2 = (0, 0)) (h₂ : ∀ c ∈ l₂, c.1 = 0 ∧ c.2.1 = 0) :
    HL Γ (l₁ ++ l₂) = HL Γ l₁ + HL Γ l₂ := by sorry
