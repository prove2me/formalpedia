-- Prove2me | Theorems.hex_b5.hex_02.Thm_UpperTheory_V_Z_J_typeII_of_blochKato_localPoint
-- name    : UpperTheory.V.Z.J.typeII_of_blochKato_localPoint
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T03:11:04.289408+00:00
-- url     : https://prove2.me/theorems/b5029ac4-b15f-57ce-bdb9-de5f09f0f4e8
-- title:
--   J: type II of bloch Kato local Point
-- statement:
--   The J construction uses the type II of bloch Kato local Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/WeightInfinitesimalCharacters/TypeIIOfBlochKatoLocalPoint.lean#L11-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/WeightInfinitesimalCharacters/TypeIIOfBlochKatoLocalPoint.lean#L11-L116

import Definitions.hex_cb.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SphericalDecomposition_KatoTwoW
import Definitions.hex_e6.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_GaloisRepresentationTypes_ReducibleThreeDim
import Definitions.hex_ee.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_WeightInfinitesimalCharacters_TypeIIOfBlochKatoLocalPoint
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_c6.hex_44.Thm_Formalism_FG_InvIntVAux_decomp
import Theorems.hex_bc.hex_c6.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_decomp
import Theorems.hex_0e.hex_6d.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_decomp
import Theorems.hex_4a.hex_40.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_decomp
import Theorems.hex_b2.hex_4a.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_decomp
import Theorems.hex_ab.hex_56.Thm_Formalism_FourierDecayAlt_P_NFRadRedA_decomp
import Theorems.hex_15.hex_71.Thm_Formalism_FourierDecayAlt_P_NFx2_decomp
import Theorems.hex_1e.hex_ce.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_decomp
import Theorems.hex_71.hex_2b.Thm_Formalism_FourierDecayAlt_P_S3x8_decomp
import Theorems.hex_d4.hex_88.Thm_Formalism_GM_QuotientRingDecomposition_decomp
import Theorems.hex_85.hex_00.Thm_Formalism_GM_leadingTermLemmas_decomp
import Theorems.hex_0e.hex_c5.Thm_Formalism_HC_Der_decomp
import Theorems.hex_b2.hex_c3.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsASD_decomp
import Theorems.hex_a2.hex_c8.Thm_Formalism_IncomingBounds_FlowLoadBounds_pair_eq
import Theorems.hex_34.hex_4c.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_LowHighPartSplit_decomp
import Theorems.hex_5a.hex_18.Thm_Formalism_InvariantFactorPaths_KP_LL_decomp
import Theorems.hex_66.hex_39.Thm_Formalism_L2_SG_Pf_FormAllPf_decomp
import Theorems.hex_36.hex_b5.Thm_Formalism_L2_SG_Pf_LatDictZ_Z3_decomp
import Theorems.hex_7c.hex_78.Thm_Formalism_L2_SG_Pf_LatEx_decomp
import Theorems.hex_cb.hex_ee.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_decomp
import Theorems.hex_37.hex_b5.Thm_Formalism_L2_SG_PoincareInHH_Cut_decomp
import Theorems.hex_5b.hex_12.Thm_Formalism_LT_InvIntP_decomp
import Theorems.hex_20.hex_fc.Thm_Formalism_MainNotions_G_Inhab_decomp
import Theorems.hex_59.hex_95.Thm_Formalism_MainNotions_LocalModelPeriodLattices_decomp
import Theorems.hex_39.hex_39.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FrTanAlg_decomp
import Theorems.hex_4d.hex_5f.Thm_GlobalTheory_EtaProduct_decomp
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_GalChar_pair_eq
import Theorems.hex_98.hex_6b.Thm_GlobalTheory_IdemModTwo_SplitAt_decomp
import Theorems.hex_1c.hex_12.Thm_GlobalTheory_KS_EpsBundle_decomp
import Theorems.hex_93.hex_64.Thm_GlobalTheory_KeyFam_SameLam_IsProd_push
import Theorems.hex_05.hex_6e.Thm_GlobalTheory_KeyIsoNormal_NormalIn_push
import Theorems.hex_f2.hex_fe.Thm_GlobalTheory_LGrp_LeviDatum_decomp
import Theorems.hex_fe.hex_03.Thm_GlobalTheory_MemLoc_TateTwist_decomp
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_ec.hex_71.Thm_GlobalTheory_Proof_latticeSandwich_of_latticeNormalForm_decomp
import Theorems.hex_b3.hex_e9.Thm_GlobalTheory_Proof_lattice_normal_form_coordinates_decomp
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_d5.hex_6c.Thm_GlobalTheory_TriangleColumns_decomp
import Theorems.hex_74.hex_6e.Thm_GlobalTheory_TriangleRows_decomp
import Theorems.hex_13.hex_ad.Thm_GlobalTheory_UnitarySwap_SelfDual_decomp
import Theorems.hex_e6.hex_93.Thm_PIW_AdelicOrbitU_decomp
import Theorems.hex_1f.hex_cd.Thm_PI_KoszulExact_decomp
import Theorems.hex_56.hex_fb.Thm_PI_LevelKSplit_W_NCL_decomp
import Theorems.hex_3e.hex_af.Thm_PI_ScPiBuildW_Loc_LocFrame_decomp
import Theorems.hex_52.hex_12.Thm_PI_StabSplit_Alg_decomp
import Theorems.hex_80.hex_be.Thm_PI_TwistedEisensteinNonvanishing_W_NTA_decomp
import Theorems.hex_46.hex_18.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_decomp
import Theorems.hex_a0.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_H1_RB_decomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.GalOfCusp Matrix IsLocalRing
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Alg UpperTheory.V.U3
open UpperTheory.V.Th.ReducibleThreeDim

theorem UpperTheory.V.Z.J.typeII_of_blochKato_localPoint :
    U3.CohInp → Z.Kato.KatoTwo → Th.RigII → ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {K : Type} [Field K] [NumberField K] [IsCMField K] [Algebra K Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} {N : ℕ} [NeZero N] {e : ℕ} {ψ : DirichletCharacter c.O N} (D : Dat Ω K c e ψ) {U : D.ULoc} {g₁ : G ℚ Ω}, D.Marked g₁ → ∀ (S : D.Ring U g₁) (f : S.R →ₐ[c.O] PadicAlgCl l), IsLocPt f → ∀ ι : Qbar l ≃+* ℂ, TypeII D.η (push f S.r.hom) → (∀ W : G ℚ Ω →* GL (Fin 2) (PadicAlgCl l), D.IsExt (push f S.r.hom) W → D.IsModular ι W) → Af.BlochKatoSelmerVanishes l (adRep (push f S.r.hom)) := by sorry
