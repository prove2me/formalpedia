-- Prove2me | Theorems.hex_97.hex_8f.Thm_GlobalTheory_CompanionTheory_Ar_FramePeriods_core
-- name    : GlobalTheory.CompanionTheory.Ar.FramePeriods.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T08:28:03.979406+00:00
-- url     : https://prove2.me/theorems/978f4eac-5b54-5c28-a548-c1bff080670d
-- title:
--   Frame Periods: core
-- statement:
--   The Frame Periods construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GlobalPairSumGramBound.lean#L70-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GlobalPairSumGramBound.lean#L70-L151

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_a6.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsBdryChartOfHol
import Definitions.hex_f1.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodsRiemannFormStatement
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_ca.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixConjugationStatement
import Definitions.hex_e8.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConjugatePointSameCentreStatement
import Definitions.hex_8b.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameDomainInSegreChartStatement
import Definitions.hex_de.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductMapIffStatement
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_a6.hex_e0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_UnLocal
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_68.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartLocalNormalFormStatement
import Definitions.hex_81.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicCoordsOfGenericPointStatement
import Definitions.hex_03.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicDiscOverNumberFieldRingStatement
import Definitions.hex_a7.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryDiscMapEmbeddingFixedStatement
import Definitions.hex_9a.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeTangentVectorsAffineOpenStatement
import Definitions.hex_39.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicDiscInAffineOpenStatement
import Definitions.hex_6e.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianMapTangentCoordinatesStatement
import Definitions.hex_8c.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartLatticeTangentCoordinatesStatement
import Definitions.hex_38.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGeneratedSumSpecializationStatement
import Definitions.hex_0f.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGeneratedSumSpecializationFrameStatement
import Definitions.hex_e6.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelComplexLinearComparisonStatement
import Definitions.hex_f0.hex_de.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TBijectiveStatement
import Definitions.hex_b8.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsConjugateLogPeriodsStatement
import Definitions.hex_de.hex_3f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjugateRootZeroSecond
import Definitions.hex_37.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GlobalPairSumGramBound
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_6d.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_GrNorm_core
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_12.hex_8f.Thm_GlobalTheory_FamSiegel_core
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_JetSer_IntTrans_core
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_9e.hex_4f.Thm_GlobalTheory_SS_Dil_core
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_23.hex_00.Thm_GlobalTheory_SS_FrobTorsion_core
import Theorems.hex_9b.hex_76.Thm_GlobalTheory_SS_LinCore_core
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_06.hex_ea.Thm_GlobalTheory_TorsFrameInt_core
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_35.hex_be.Thm_GlobalTheory_UT_MixedConv_core
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_d4.hex_4f.Thm_GlobalTheory_UU_SpecialPairing_core
import Theorems.hex_b5.hex_d0.Thm_GlobalTheory_UU_SymSec_core
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_UnRep_WeakApprox_core
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_4d.hex_0b.Thm_GlobalTheory_ZH_MulExtend_core
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_ce.hex_59.Thm_GlobalTheory_ZJ_TestNorm_IsLift_centre
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_c7.hex_1d.Thm_GlobalTheory_ZM_SymmCommutant_core
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FramePeriods

theorem GlobalTheory.CompanionTheory.Ar.FramePeriods.core {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω} (𝔐 : HodgeCpt Y S y)
    (a b : CMType H ⊕ CMType H) (N : ℕ) (bb : Fin N → ↥(𝔐.Vgen a ⊔ 𝔐.Vgen b)) (n a₀ : ℕ)
    (p : (Fin n → ℂ) → (Sp ℂ ⟶ 𝔐.X)) (τ : c.F →+* ℂ) (hpq : 1 ≤ D.p + D.q)
    (hτ : (τ.comp (IntermediateField.inclusion c.le).toRingHom) (baseKA l).ρ = H.rt0) (ha : a₀ ≤ n)
    (hp : IsHolTo (Metric.ball 0 1) p)
    (hc : ∀ u ∈ Metric.ball (0 : Fin n → ℂ) 1, p u ≫ 𝔐.f ≫ Y.s = spMap (τ.comp (algebraMap (𝓞 c.F) c.F)))
    (hi : ∀ u ∈ Flat.punct n a₀ 1, 𝔐.Interior (p u)) (h0 : genPt 𝔐.ξ ⤳ centre (p 0))
    (hfr : (Lat.comap (fun p => 𝔐.V a p ⊔ 𝔐.V b p) (𝔐.Vgen a ⊔ 𝔐.Vgen b).subtype).IsFrameAt bb ⟨centre (p 0), h0⟩) :
    ∃ (g : ℕ) (Λ : Type) (_ : AddCommGroup Λ) (L : Flat.LogPeriods n a₀ g Λ) (ρ : ℝ)
      (U : Fin N → (Fin n → ℂ) → Fin g → ℂ), 0 < ρ ∧ ρ ≤ 1 ∧
      (∀ k, DifferentiableOn ℂ (U k) (Metric.ball 0 1)) ∧ LinearIndependent ℂ (fun k => U k 0) ∧
      ∀ u ∈ Flat.punct n a₀ 1, 𝔐.M.GramAt 𝔐.t.PP.L (p ((ρ : ℂ) • u))
        (fun k => ((bb k : ↥(𝔐.Vgen a ⊔ 𝔐.Vgen b)) : 𝔐.Li)) (HodgeMetric.periodGram L U u) := by sorry
