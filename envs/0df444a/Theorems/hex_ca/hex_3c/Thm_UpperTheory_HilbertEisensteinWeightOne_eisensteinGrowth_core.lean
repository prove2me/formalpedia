-- Prove2me | Theorems.hex_ca.hex_3c.Thm_UpperTheory_HilbertEisensteinWeightOne_eisensteinGrowth_core
-- name    : UpperTheory.HilbertEisensteinWeightOne.eisensteinGrowth.core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T14:51:58.470678+00:00
-- url     : https://prove2.me/theorems/ca3cac06-30a9-52f3-a52e-f759088f5477
-- title:
--   eisenstein Growth: core
-- statement:
--   The eisenstein Growth construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/EisensteinGrowth.lean#L204-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/EisensteinGrowth.lean#L204-L276

import Definitions.hex_da.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_AbsPInfModuleSection
import Definitions.hex_ba.hex_38.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_PFinInvModuleSectionMul
import Definitions.hex_f4.hex_27.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_EisensteinGrowth
import Theorems.hex_84.hex_b5.Thm_Formalism_BehrendSets_E3_core
import Theorems.hex_1a.hex_9e.Thm_Formalism_CountingSumsFrames_RoomIProof_core
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core
import Theorems.hex_f6.hex_f7.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_core
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_a9.hex_99.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_core
import Theorems.hex_77.hex_c8.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_core
import Theorems.hex_b8.hex_1d.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_core
import Theorems.hex_69.hex_eb.Thm_Formalism_FourierDecayAlt_P_Fr5_core
import Theorems.hex_93.hex_71.Thm_Formalism_FourierDecayAlt_P_G9_core
import Theorems.hex_34.hex_9c.Thm_Formalism_FourierDecayAlt_P_HenselRootsBounded_core
import Theorems.hex_3c.hex_85.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_B_core
import Theorems.hex_b0.hex_33.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_core
import Theorems.hex_75.hex_56.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_Adic_core
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_1b.hex_00.Thm_Formalism_FourierDecayAlt_P_NthRootMeasurability_core
import Theorems.hex_ef.hex_91.Thm_Formalism_FourierDecayAlt_P_ScalarCastIdentities_core
import Theorems.hex_1c.hex_c0.Thm_Formalism_FourierDecayAlt_P_StrictBoxOrder_core
import Theorems.hex_67.hex_27.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_core
import Theorems.hex_c6.hex_0f.Thm_Formalism_GM_leadingTermLemmas_core
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_71.hex_eb.Thm_Formalism_HermitianLattices_Ext_L3_PinD_core
import Theorems.hex_0d.hex_51.Thm_Formalism_HermitianLattices_Ext_L3_WCC_core
import Theorems.hex_48.hex_89.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_DHF_core
import Theorems.hex_1f.hex_d7.Thm_Formalism_IndefR_LatticeTransfer_core
import Theorems.hex_75.hex_0b.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Branch_core
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_ad.hex_30.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_core
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_fe.hex_f9.Thm_Formalism_L2_SG_Pf_LatDictZ_Z0_SGC_core
import Theorems.hex_cd.hex_4a.Thm_Formalism_L2_SG_Pf_LocUnramP_core
import Theorems.hex_82.hex_41.Thm_Formalism_L2_SG_Pf_VanishNConj_core
import Theorems.hex_e6.hex_ae.Thm_Formalism_L2_S_Pv_SmoothIrredBK_core
import Theorems.hex_5a.hex_39.Thm_Formalism_L2_Th1_F_EtaEis_core
import Theorems.hex_e4.hex_f4.Thm_Formalism_L2_Th1_F_ThreeTermRelation_core
import Theorems.hex_5e.hex_63.Thm_Formalism_LatticeBaseChangeAlt_LatticeIndexBis_core
import Theorems.hex_4c.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_core
import Theorems.hex_b3.hex_65.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_core
import Theorems.hex_06.hex_e2.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_core
import Theorems.hex_06.hex_0e.Thm_Formalism_MainNotions_G_symbolGeneratorData_core
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_8e.hex_21.Thm_Formalism_NG_QuotientPowerLengths_core
import Theorems.hex_f6.hex_cd.Thm_Formalism_NormUnitaryCountingLemmas_H1OnPoints_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_23.hex_1a.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyCore_core
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_70.hex_82.Thm_GlobalTheory_ChooseForms_core
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_12.hex_8f.Thm_GlobalTheory_FamSiegel_core
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e2.hex_a3.Thm_GlobalTheory_InertChar_core
import Theorems.hex_13.hex_98.Thm_GlobalTheory_InertDoubleCoset_core
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_JetSer_IntTrans_core
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_d4.hex_c0.Thm_GlobalTheory_ResOrder_core
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9e.hex_4f.Thm_GlobalTheory_SS_Dil_core
import Theorems.hex_23.hex_00.Thm_GlobalTheory_SS_FrobTorsion_core
import Theorems.hex_9b.hex_76.Thm_GlobalTheory_SS_LinCore_core
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_17.hex_7b.Thm_GlobalTheory_SymLin_core
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_06.hex_ea.Thm_GlobalTheory_TorsFrameInt_core
import Theorems.hex_35.hex_be.Thm_GlobalTheory_UT_MixedConv_core
import Theorems.hex_d4.hex_4f.Thm_GlobalTheory_UU_SpecialPairing_core
import Theorems.hex_b5.hex_d0.Thm_GlobalTheory_UU_SymSec_core
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_UnRep_WeakApprox_core
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_4d.hex_0b.Thm_GlobalTheory_ZH_MulExtend_core
import Theorems.hex_c7.hex_1d.Thm_GlobalTheory_ZM_SymmCommutant_core
import Theorems.hex_68.hex_31.Thm_MassDataMassesW_NLev_core
import Theorems.hex_a2.hex_95.Thm_PIW_AdelicOrbitU_core
import Theorems.hex_ef.hex_88.Thm_PI_ScalarPairDr_W_core
import Theorems.hex_f4.hex_9d.Thm_PI_SzCt_UnitaryGroupMassFormula_rowA
import Theorems.hex_29.hex_64.Thm_PI_SzEatI_W_core
import Theorems.hex_3f.hex_0c.Thm_PI_TwistedEisensteinNonvanishing_W_core
import Theorems.hex_98.hex_e8.Thm_PI_UnitaryGroupMassFormula_IdCellInSW_core
import Theorems.hex_55.hex_75.Thm_PsiCondAllPf_core
import Theorems.hex_9f.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_core
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open scoped Matrix
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.eisensteinGrowth
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.HilbertEisensteinWeightOne.eisensteinGrowth.core {Ψ : (Fin 2 → Ad F) → ℂ} {e : HeightOneSpectrum (𝓞 F) → ℤ} (D : 𝓞 F) (hD0 : D ≠ 0)
    (hD : ∀ w, ∀ x : w.adicCompletion F, Valued.v x ≤ WithZero.exp (e w) →
      Valued.v (algebraMap F (w.adicCompletion F) (D : F) * x) ≤ 1)
    (hΨ : ∀ v, ‖Ψ v‖ ≤ ‖arch (UpperTheory.V.TR.pInf F (v 0)) (UpperTheory.V.TR.pInf F (v 1))‖ *
      (open Classical in if boxP e v then 1 else 0))
    {K : Set (Ideles F)} (hK : IsCompact K) (Mf' : Matrix (Fin 2) (Fin 2) (Af F)) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ a ∈ K, ∀ t : {r : ℝ // 0 < r}, 1 ≤ (t : ℝ) →
      ∀ M M' : Matrix (Fin 2) (Fin 2) (Ad F), M * M' = 1 → M'.map (pFin F) = Mf' →
      Summable (fun ξ : {ξ : Fin 2 → F // ξ ≠ 0} =>
        ‖Ψ (rowA ξ.1 ᵥ* (((moduleSection (w0 F) t * a : Ideles F) : Ad F) • M))‖) ∧
      ∑' ξ : {ξ : Fin 2 → F // ξ ≠ 0},
        ‖Ψ (rowA ξ.1 ᵥ* (((moduleSection (w0 F) t * a : Ideles F) : Ad F) • M))‖ ≤
          C * ((t : ℝ) ^ 2)⁻¹ * (1 + mn M') ^ N := by sorry
