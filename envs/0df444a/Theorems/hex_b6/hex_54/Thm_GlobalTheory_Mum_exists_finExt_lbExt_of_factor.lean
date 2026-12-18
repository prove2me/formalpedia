-- Prove2me | Theorems.hex_b6.hex_54.Thm_GlobalTheory_Mum_exists_finExt_lbExt_of_factor
-- name    : GlobalTheory.Mum.exists_finExt_lbExt_of_factor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:25:45.342147+00:00
-- url     : https://prove2.me/theorems/b6545639-e5d2-5a49-9221-6e08c92518f2
-- title:
--   Mum: exists fin Ext lb Ext of factor
-- statement:
--   The Mum construction uses the exists fin Ext lb Ext of factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteExtensionSymmBundleExtensionOnFactor.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteExtensionSymmBundleExtensionOnFactor.lean#L18-L27

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_e2.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPrincipalPolarisationExtendsSemiAbelianStatement
import Definitions.hex_11.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationGenericFibreEqSiegelFibrePullback
import Definitions.hex_52.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionSymmBundleExtensionOnFactor
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum

theorem GlobalTheory.Mum.exists_finExt_lbExt_of_factor : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D D' : DegData R (maximalIdeal R)) (F : Factor D.toPre D'.toPre) (A' : PolAV (Sp (FractionRing R))) (G' : Over (Sp R)) [GrpObj G'] [IsCommMonObj G'], IsSemiAbelian G' → ∀ (U' : Unif (maximalIdeal R) D' A' G') (oA : A'.OAct F.O) (oG : RingAct G' F.O), U'.toUnifPre.OLinear F.O F.o oA oG → ∀ (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (inc : G ⟶ G') (pr : G' ⟶ G), IsMonHom inc → IsMonHom pr → inc ≫ pr = 𝟙 G → pr ≫ inc = oG.act F.e → ∀ (A : PolAV (Sp (FractionRing R))) (gen : ((Over.pullback (jK R)).obj G) ≅ A.A), IsMonHom gen.hom → ExtLam G (A.L.pull gen.hom.left) ((abelian₂ G' U'.LG.L).pull (lift (fst G G ≫ inc) (snd G G ≫ inc ≫ oG.act F.f) : G2 G ⟶ G2 G').left) → ∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W], GlobalTheory.LN.CDvr W → ∀ φ : R →+* W, Function.Injective φ → IsLocalHom φ → ∀ (GW : Over (Sp W)) [GrpObj GW] [IsCommMonObj GW] (βW : GW.left ⟶ G.left) (DW : DegData W (maximalIdeal W)) (AW : PolAV (Sp (FractionRing W))) (UW : Unif (maximalIdeal W) DW AW GW) (κ : pullback GW.hom (jK W) ⟶ pullback G.hom (jK R)), IsGrpPullback GW G (spMap φ) βW → κ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ βW → LBIso (UW.LG.L.pull (pullback.fst GW.hom (jK W))) ((A.L.pull gen.hom.left).pull κ) → ∃ (R' : Type) (_ : CommRing R') (_ : IsDomain R') (_ : IsLocalRing R') (ρ : R →+* R') (G₁ : Over (Sp R')) (_ : GrpObj G₁) (_ : IsCommMonObj G₁) (β : G₁.left ⟶ G.left) (κ₁ : pullback G₁.hom (jK R') ⟶ pullback G.hom (jK R)) (L₁ : LB G₁.left), FinExt ρ ∧ IsGrpPullback G₁ G (spMap ρ) β ∧ κ₁ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ β ∧ L₁.IsLB ∧ LBIso (L₁.pull (pullback.fst G₁.hom (jK R'))) ((A.L.pull gen.hom.left).pull κ₁) := by sorry
