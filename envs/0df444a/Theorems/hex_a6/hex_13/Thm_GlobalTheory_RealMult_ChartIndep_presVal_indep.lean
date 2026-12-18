-- Prove2me | Theorems.hex_a6.hex_13.Thm_GlobalTheory_RealMult_ChartIndep_presVal_indep
-- name    : GlobalTheory.RealMult.ChartIndep.presVal_indep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:13:53.775046+00:00
-- url     : https://prove2.me/theorems/a6139df9-268b-5d66-a2f5-ddeb0a21ba99
-- title:
--   Chart Indep: pres Val indep
-- statement:
--   The Chart Indep construction uses the pres Val indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorEvalOneTmulMul.lean#L373-L407
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorEvalOneTmulMul.lean#L373-L407

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_40.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitObj
import Definitions.hex_9d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDPModel
import Definitions.hex_49.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRuleUnitObjOfCovers
import Definitions.hex_07.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructurePullbackExists
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatCoverWithLevel
import Definitions.hex_f2.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderSt
import Definitions.hex_68.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidConstantStatement
import Definitions.hex_5c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidCubeStatement
import Definitions.hex_fa.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidFiniteOrderStatement
import Definitions.hex_01.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidSeparatedStatement
import Definitions.hex_d1.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidSerreAmpleStatement
import Definitions.hex_1e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidLevelRigidStatement
import Definitions.hex_05.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructurePowerSplitStatement
import Definitions.hex_cb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureCrtCombineStatement
import Definitions.hex_a9.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetGeneratorPullbackRuleStatement
import Definitions.hex_5d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorEvalOneTmulMul
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.RealMult.RuleDescend
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.ChartIndep
variable {F : Type} [Field F] [NumberField F] {𝔠 : FracId F} {R₀ : Type} [CommRing R₀] {k : ℕ}

theorem GlobalTheory.RealMult.ChartIndep.presVal_indep : GlobalTheory.Published.DelignePappasModel → ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (𝔠 : FracId F)
  (N : ℕ), 3 ≤ N → ∀ (M : Scheme.{0}) (s : M ⟶ Sp (Localization.Away (N : ℤ))) (U : Obj F 𝔠 M) (α : U.Level N)
  (V : M.Opens), IsDPModel N s U α V →
  ∀ (R₀ : Type) [CommRing R₀] (k : ℕ) (r₀ : Rule (rapObj 𝔠) R₀ k),
  (∀ (N' : ℕ) (M' : Scheme.{0}) (s' : M' ⟶ Sp (Localization.Away (N' : ℤ))) (U' : Obj F 𝔠 M') (α' : U'.Level N')
    (V' : M'.Opens), 3 ≤ N' → IsDPModel N' s' U' α' V' → (∀ (W : M'.Opens) (hW : IsAffineOpen W) (Y : Obj F 𝔠 (Sp Γ(M', W))) (φY : Y.A.left ⟶ U'.A.left),
    Y.IsPullBy U' hW.fromSpec φY → ∀ δY : Y.DetGen, ∃ h : R₀ ⊗[ℤ] Γ(M', W), IsChartFun r₀ Y δY h)) →
  (∀ (W₁ : M.Opens) (hW₁ : IsAffineOpen W₁) (Y₁ : Obj F 𝔠 (Sp Γ(M, W₁))) (φ₁ : Y₁.A.left ⟶ U.A.left),
    Y₁.IsPullBy U hW₁.fromSpec φ₁ → ∀ (δ₁ : Y₁.DetGen) (h₁ : R₀ ⊗[ℤ] Γ(M, W₁)), IsChartFun r₀ Y₁ δ₁ h₁ →
  ∀ (W₂ : M.Opens) (hW₂ : IsAffineOpen W₂) (Y₂ : Obj F 𝔠 (Sp Γ(M, W₂))) (φ₂ : Y₂.A.left ⟶ U.A.left),
    Y₂.IsPullBy U hW₂.fromSpec φ₂ → ∀ (δ₂ : Y₂.DetGen) (h₂ : R₀ ⊗[ℤ] Γ(M, W₂)), IsChartFun r₀ Y₂ δ₂ h₂ →
  ∀ (R : Type) [CommRing R] [Algebra R₀ R] (X : Obj F 𝔠 (Sp R)) (δ : X.DetGen)
    (ψ₁ : Γ(M, W₁) →+* R) (χ₁ : X.A.left ⟶ Y₁.A.left) (ψ₂ : Γ(M, W₂) →+* R) (χ₂ : X.A.left ⟶ Y₂.A.left),
    X.IsPullBy Y₁ (spMap ψ₁) χ₁ → X.IsPullBy Y₂ (spMap ψ₂) χ₂ →
    ∀ v₁ v₂ : R, IsPresVal k δ₁ h₁ δ ψ₁ χ₁ v₁ → IsPresVal k δ₂ h₂ δ ψ₂ χ₂ v₂ → v₁ = v₂) := by sorry
