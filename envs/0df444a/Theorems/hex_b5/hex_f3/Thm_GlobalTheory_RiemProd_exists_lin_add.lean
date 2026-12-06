-- Prove2me | Theorems.hex_b5.hex_f3.Thm_GlobalTheory_RiemProd_exists_lin_add
-- name    : GlobalTheory.RiemProd.exists_lin_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:10:52.339325+00:00
-- url     : https://prove2.me/theorems/b5f3cf64-f0b7-50e1-bfe1-8cded9e42da2
-- title:
--   Riem Prod: exists lin add
-- statement:
--   The Riem Prod construction uses the exists lin add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannDataProductProjection.lean#L175-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannDataProductProjection.lean#L175-L205

import Mathlib
import Definitions.hex_88.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProd
import Definitions.hex_c9.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannDualFormIndep
import Definitions.hex_b8.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannDataProductProjection
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem GlobalTheory.RiemProd.exists_lin_add : ∀ (S : Scheme.{0}) (P P₁ P₂ : PPAS S) (π₁ : P.A ⟶ P₁.A) (π₂ : P.A ⟶ P₂.A), IsMonHom π₁ →
    IsMonHom π₂ → P.c = CechPic.pull (π₁ ⊗ₘ π₁).left P₁.c + CechPic.pull (π₂ ⊗ₘ π₂).left P₂.c →
    ∀ (y : Sp ℂ ⟶ S) (d : P.RiemannData y) (d₁ : P₁.RiemannData y) (d₂ : P₂.RiemannData y),
    ∃ (Q₁ : (Fin P.g → ℂ) →ₗ[ℂ] (Fin P₁.g → ℂ)) (Q₂ : (Fin P.g → ℂ) →ₗ[ℂ] (Fin P₂.g → ℂ)),
      (∀ z, (d₁.u.ex (Q₁ z)).left ≫ d₁.φ = (d.u.ex z).left ≫ d.φ ≫ π₁.left) ∧
      (∀ z, (d₂.u.ex (Q₂ z)).left ≫ d₂.φ = (d.u.ex z).left ≫ d.φ ≫ π₂.left) ∧
      ∀ z w, HermFrame.form d.H z w = HermFrame.form d₁.H (Q₁ z) (Q₁ w) + HermFrame.form d₂.H (Q₂ z) (Q₂ w) := by sorry
