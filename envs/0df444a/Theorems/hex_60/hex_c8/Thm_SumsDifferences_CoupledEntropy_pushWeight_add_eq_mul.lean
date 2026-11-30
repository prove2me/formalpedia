-- Prove2me | Theorems.hex_60.hex_c8.Thm_SumsDifferences_CoupledEntropy_pushWeight_add_eq_mul
-- name    : SumsDifferences.CoupledEntropy.pushWeight_add_eq_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:04:29.636799+00:00
-- url     : https://prove2.me/theorems/60c8b256-b620-44f6-8a01-6dfccff5a392
-- title:
--   Coupled Entropy: push Weight add eq mul
-- statement:
--   **Convolution as a pushforward.**  If `F₁` has law `h₁` and `F₂` has law `h₂` (on two
--   independent coordinates), then `F₁ + F₂` has law `h₁ * h₂`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L158-L186
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L158-L186

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem SumsDifferences.CoupledEntropy.pushWeight_add_eq_mul {α β : Type*} {Ω₁ : Finset α} {Ω₂ : Finset β}
    {w₁ : α → ℝ} {w₂ : β → ℝ} {F₁ : α → G} {F₂ : β → G} {h₁ h₂ : AddMonoidAlgebra ℝ G}
    (hw₁ : ∀ u, pushWeight Ω₁ w₁ F₁ u = h₁.coeff u) (hw₂ : ∀ v, pushWeight Ω₂ w₂ F₂ v = h₂.coeff v)
    (z : G) :
    pushWeight (Ω₁ ×ˢ Ω₂) (productLaw w₁ w₂) (fun ω => F₁ ω.1 + F₂ ω.2) z = (h₁ * h₂).coeff z := by sorry
