-- Prove2me | Theorems.hex_b0.hex_38.Thm_GlobalTheory_SiegExtend_exists_bundle
-- name    : GlobalTheory.SiegExtend.exists_bundle
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:21:48.415079+00:00
-- url     : https://prove2.me/theorems/b038f5bc-4dfa-526d-92ec-7d32b57a01ac
-- title:
--   Sieg Extend: exists bundle
-- statement:
--   The Sieg Extend construction uses the exists bundle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrincipalSiegelObjectExtensionAbelianLocus.lean#L91-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrincipalSiegelObjectExtensionAbelianLocus.lean#L91-L133

import Mathlib
import Definitions.hex_40.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMumfordFamOfSubsingleton
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_aa.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleOfGenericFibreNormalLocalDomainStatement
import Definitions.hex_1e.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NondegeneratePairingOfGenericFibreStatement
import Definitions.hex_90.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelBasisEveryGeometricPointLocalRingStatement
import Definitions.hex_8f.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPairingDeterminedAtGenericPointStatement
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_5a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDescendsFromGenericFibre
import Definitions.hex_10.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelExtends
import Definitions.hex_62.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilIsDiagRoot
import Definitions.hex_2a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmEndomorphismPlaceIntegral
import Definitions.hex_0e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarisedExtensionFinite
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
import Definitions.hex_b1.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverOfIsIso
import Definitions.hex_c3.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsRegularLocalRingOfFlatOfMapEqMaximalIdeal
import Definitions.hex_e4.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianTorsionFiniteAndMulNSurjective
import Definitions.hex_01.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecialisationWithThetaPoint
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Definitions.hex_e1.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionTranslatesCoverSemiAbelian
import Definitions.hex_ad.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrincipalSiegelObjectExtensionAbelianLocus
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_35.hex_ec.Thm_GlobalTheory_LineNorm_Glue_IsChart_pull
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_SectionCount_PolyHom_sq
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_72.hex_96.Thm_GlobalTheory_ThetaModelGroup_IsLevel_sq
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_93.hex_2d.Thm_GlobalTheory_WtBundle_exists_bundle
import Theorems.hex_ca.hex_5e.Thm_GlobalTheory_ZH_SecCoord_exists_bundle
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Poinc
open ReciprocityTheory.AnForm.R
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SiegExtend
open GlobalTheory.CechPic
variable {O K : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]

theorem GlobalTheory.SiegExtend.exists_bundle [IsRegularLocalRing O] {A : Over (Sp O)} [GrpObj A] {A' : Over (Sp K)} [GrpObj A']
    {φ : A'.left ⟶ A.left} {φ₂ : (A' ⊗ A').left ⟶ (A ⊗ A).left} (hA : IsAbelianScheme A)
    (h : IsGrpPullback A' A (spMap (algebraMap O K)) φ) (sq : IsSquare φ φ₂) {P' : LB (A' ⊗ A').left} (hP' : P'.IsLB)
    (r₁ : ∃ t : (P'.pull (lift (1 : A' ⟶ A') (𝟙 A')).left).Gen, t.IsGen)
    (r₂ : ∃ t : (P'.pull (lift (𝟙 A') (1 : A' ⟶ A')).left).Gen, t.IsGen)
    (sy : LBIso P' (P'.pull (lift (snd A' A') (fst A' A')).left)) :
    ∃ P : LB (A ⊗ A).left, P.IsLB ∧ LBIso P' (P.pull φ₂) ∧
      (∃ t : (P.pull (lift (1 : A ⟶ A) (𝟙 A)).left).Gen, t.IsGen) ∧
      (∃ t : (P.pull (lift (𝟙 A) (1 : A ⟶ A)).left).Gen, t.IsGen) ∧
      LBIso P (P.pull (lift (snd A A) (fst A A)).left) := by sorry
