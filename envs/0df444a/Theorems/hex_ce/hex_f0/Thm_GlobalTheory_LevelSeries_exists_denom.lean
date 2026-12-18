-- Prove2me | Theorems.hex_ce.hex_f0.Thm_GlobalTheory_LevelSeries_exists_denom
-- name    : GlobalTheory.LevelSeries.exists_denom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T01:21:54.444079+00:00
-- url     : https://prove2.me/theorems/cef06fd4-5259-5aa5-8722-419700b3a1f1
-- title:
--   Level Series: exists denom
-- statement:
--   The Level Series construction uses the exists denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SerIntAtOfSeriesRat.lean#L90-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SerIntAtOfSeriesRat.lean#L90-L133

import Mathlib
import Definitions.hex_2a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValRingLocRing
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCcIsEquivAtSerOfOneMapRowOfFive
import Definitions.hex_ef.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLettersHarmMemHHa
import Definitions.hex_29.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTorsionFreeIntOf
import Definitions.hex_7d.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConjLatUnimodBd
import Definitions.hex_46.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsHalfIdem
import Definitions.hex_55.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LowestWeightVectorsAtRows
import Definitions.hex_9f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHomogeneousOfRowDeg
import Definitions.hex_8d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsThetaFunOOfThetaAt
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_75.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralValuesAlgebraicPointsIffValueNonnegStatement
import Definitions.hex_62.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IntegralValueOfChartValues
import Definitions.hex_43.hex_0d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ModelAt
import Definitions.hex_0e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNumerator
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistSeries
import Definitions.hex_3c.hex_30.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RationalRayLevels
import Definitions.hex_cf.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacuumPairUniformLevelBoundStatement
import Definitions.hex_2c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCentralFlipThetaTranslateHalfLevelStatement
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLevelSeriesTranslateBoundedDenominatorStatement
import Definitions.hex_43.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RealRationalPointActsHarmonicSubstitutionStatement
import Definitions.hex_90.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLevelPointsTranslateMeanOfIntegralCombinatStatement
import Definitions.hex_1f.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFormsThetaShortSeriesIdentityStatement
import Definitions.hex_5d.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitSupportedClassScalarMemValuationRingStatement
import Definitions.hex_1e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReferenceTupleSecondSplittingCharacterStatement
import Definitions.hex_69.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UniformisedCoverIsDictionaryFrameCompatibleStatement
import Definitions.hex_57.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoreConstantsEqVacuumIdentityUpToPhaseStatement
import Definitions.hex_8a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacuumIdentityConstantsCoverOfDominantPinsStatement
import Definitions.hex_82.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarmonicMapExtremalVectorEqPhaseSmulLettersStatement
import Definitions.hex_f5.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemIntegralFormsOfRationalAndLocalSpansStatement
import Definitions.hex_cc.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistDeterminantMulIntegralFormsRayClassCoverStatement
import Definitions.hex_5a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SerIntAtOfSeriesRat
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e2.hex_3d.Thm_Formalism_HN_PlaceLattice_exists_denom
import Theorems.hex_dc.hex_cc.Thm_GlobalTheory_AdLat_OpenLat_exists_denom
import Theorems.hex_23.hex_de.Thm_GlobalTheory_AdelicApprox_exists_denom
import Theorems.hex_33.hex_39.Thm_GlobalTheory_CM_LieLoc_exists_denom
import Theorems.hex_32.hex_e5.Thm_GlobalTheory_CompletedLatticeFinite_exists_denom
import Theorems.hex_c9.hex_e9.Thm_GlobalTheory_DetSelfDual_exists_denom
import Theorems.hex_d6.hex_f1.Thm_GlobalTheory_GenericLB_exists_denom
import Theorems.hex_3a.hex_fc.Thm_GlobalTheory_HeckeVal_exists_denom
import Theorems.hex_5c.hex_6d.Thm_GlobalTheory_IntegralCombination_exists_denom
import Theorems.hex_67.hex_ac.Thm_GlobalTheory_NormOneChar_exists_denom
import Theorems.hex_29.hex_c4.Thm_GlobalTheory_UnApprox_exists_denom
import Theorems.hex_0b.hex_e4.Thm_PI_InvTopW_exists_denom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.LevelSeries
noncomputable section
open GlobalTheory GlobalTheory.LevelSeries

theorem GlobalTheory.LevelSeries.exists_denom {X ι : Type} [AddCommGroup X] [Module ℂ X] (J : X →ₗ[ℂ] MvPolynomial ι ℂ) (Lat : Submodule ℤ X)
    (hL : Lat.FG) (l : ℕ) (hl : l.Prime) : ∃ c : ℕ, ∀ (k : Type) [Field k] [NumberField k] (σ : k →+* ℂ)
      (la : HeightOneSpectrum (𝓞 k)) (O : Subring ℂ), ((l : ℕ) : 𝓞 k) ∈ la.asIdeal → ValRing σ la O →
      (∀ v ∈ Lat, ∀ mo, ∃ x, σ x = (J v).coeff mo) → ∀ v ∈ Lat, ∀ mo, ((l : ℂ) ^ c • J v).coeff mo ∈ O := by sorry
