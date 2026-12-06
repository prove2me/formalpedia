-- Prove2me | Theorems.hex_68.hex_ce.Thm_GlobalTheory_RiemProd_hermForm_eq_add_of_lam
-- name    : GlobalTheory.RiemProd.hermForm_eq_add_of_lam
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:10:55.524814+00:00
-- url     : https://prove2.me/theorems/68ce4984-bc0e-50c7-ae3e-a1b63a8383be
-- title:
--   Riem Prod: herm Form eq add of lam
-- statement:
--   The Riem Prod construction uses the herm Form eq add of lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannDataProductProjection.lean#L78-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannDataProductProjection.lean#L78-L135

import Mathlib
import Definitions.hex_88.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProd
import Definitions.hex_c9.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannDualFormIndep
import Definitions.hex_b8.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannDataProductProjection
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory NumberField
open Limits MonoidalCategory CartesianMonoidalCategory GlobalTheory.VB
open scoped ComplexOrder
open MonObj
open GlobalTheory.CechPic (Pic cls lam)
noncomputable section
open GlobalTheory GlobalTheory.RiemProd
open RiemIndep
open PullHermitian
variable {A A₁ A₂ : Over (Sp ℂ)} [GrpObj A] [GrpObj A₁] [GrpObj A₂] {L : LB A.left} {L₁ : LB A₁.left}
  {L₂ : LB A₂.left} {g g₁ g₂ : ℕ}

theorem GlobalTheory.RiemProd.hermForm_eq_add_of_lam (u : HolUnif A L g) (u₁ : HolUnif A₁ L₁ g₁) (u₂ : HolUnif A₂ L₂ g₂)
    (ψ₁ : A ⟶ A₁) (ψ₂ : A ⟶ A₂) (T₁ : (Fin g → ℂ) →ₗ[ℂ] (Fin g₁ → ℂ)) (T₂ : (Fin g → ℂ) →ₗ[ℂ] (Fin g₂ → ℂ))
    (hL : L.IsLB) (hL₁ : L₁.IsLB) (hL₂ : L₂.IsLB)
    (hT₁ : ∀ z, u₁.ex (T₁ z) = u.ex z ≫ ψ₁) (hT₂ : ∀ z, u₂.ex (T₂ z) = u.ex z ≫ ψ₂)
    {H : Matrix (Fin g) (Fin g) ℂ} {H₁ : Matrix (Fin g₁) (Fin g₁) ℂ} {H₂ : Matrix (Fin g₂) (Fin g₂) ℂ}
    {χ : u.Λ → ℂ} {χ₁ : u₁.Λ → ℂ} {χ₂ : u₂.Λ → ℂ} (hA : u.IsAH H χ) (hA₁ : u₁.IsAH H₁ χ₁)
    (hA₂ : u₂.IsAH H₂ χ₂)
    (h : lam (cls L hL) (𝟙 A) (𝟙 A) = lam (cls L₁ hL₁) ψ₁ ψ₁ + lam (cls L₂ hL₂) ψ₂ ψ₂) (z w : Fin g → ℂ) :
    hermForm H z w = hermForm H₁ (T₁ z) (T₁ w) + hermForm H₂ (T₂ z) (T₂ w) := by sorry
