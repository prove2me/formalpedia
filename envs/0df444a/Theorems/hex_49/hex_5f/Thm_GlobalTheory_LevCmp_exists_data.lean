-- Prove2me | Theorems.hex_49.hex_5f.Thm_GlobalTheory_LevCmp_exists_data
-- name    : GlobalTheory.LevCmp.exists_data
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T18:54:02.14978+00:00
-- url     : https://prove2.me/theorems/495f1477-6ed8-5b72-8342-aa1030dfa4ba
-- title:
--   Lev Cmp: exists data
-- statement:
--   The Lev Cmp construction uses the exists data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StatementCOfCasselmanWallach.lean#L198-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StatementCOfCasselmanWallach.lean#L198-L238

import Mathlib
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_6b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsHecke
import Definitions.hex_27.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChoiceSideOfTwistedStatement
import Definitions.hex_60.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceHeckeOperatorScalarOnSpherical
import Definitions.hex_6e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupTiedOfMuIsW
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_b8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemParahoricOfScalarActionOnRamifiedParahoricForStatement
import Definitions.hex_90.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceEqOfAutomorphismMapsParahoricStatement
import Definitions.hex_af.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdditiveCharacterEqOfCommonUnipotentLevelEigenveStatement
import Definitions.hex_56.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterSplitPlaceComponentUniqueStatement
import Definitions.hex_1e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProductLevelEqOfLocalAgreementStatement
import Definitions.hex_be.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpperParahoricLowerDetUnitAndSuperdiagIntegralStatement
import Definitions.hex_96.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsClassTrivialStabiliserAtTypePlaceStatement
import Definitions.hex_88.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAlgebraicModularFormOfTrivialStabiliStatement
import Definitions.hex_c7.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpectedShapeLevelIntegralAndUnipotentAtTypePlacStatement
import Definitions.hex_00.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypePlacesUnionRamifiedPlacesFiniteStatement
import Definitions.hex_ca.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalUnitCharacterNontrivialStatement
import Definitions.hex_c6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankAlgebraicModularFormsComplexificationStatement
import Definitions.hex_4f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProductLevelDefiniteFormsRealisationAtTwistStatement
import Definitions.hex_0a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodPlacesAllStatesStatement
import Definitions.hex_1c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BadPlacesSubOfAdmissibleTwistStatement
import Definitions.hex_1f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideReadHeckeOfAdmissibleTwistStatement
import Definitions.hex_77.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceOfAdmissibleTwistStatement
import Definitions.hex_ea.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JointEtaOfAdmissibleTwistStatement
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellWeightOfAdmissibleTwistStatement
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistConductorsAvoidExcludedPrimesStatement
import Definitions.hex_13.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGaloisCharacterOfFiniteOrderHeckeCharacterStatement
import Definitions.hex_4f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisCharacterAntiRamifiedExactlyStatement
import Definitions.hex_6c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingClassGroupDescentOfCoeffFieldTwistStatement
import Definitions.hex_ec.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingClassGroupDescentsDifferByPowerPrimeToLStatement
import Definitions.hex_c4.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistReadingInducesSideEmbeddingFixedFieldStatement
import Definitions.hex_bd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComplexEmbeddingReadingFractionRingOverCoeStatement
import Definitions.hex_a2.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StatementCOfCasselmanWallach
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_6e.hex_39.Thm_Formalism_L2_SG_Pf_admitted_c1
import Theorems.hex_45.hex_42.Thm_Formalism_L2_SG_Pf_admitted_c2
import Theorems.hex_67.hex_2d.Thm_Formalism_L2_SG_Pf_admitted_c3
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_d1.hex_87.Thm_Formalism_MainNotions_G_Joints_F6_c1
import Theorems.hex_f8.hex_fd.Thm_Formalism_MainNotions_G_Joints_F6_c2
import Theorems.hex_1a.hex_99.Thm_Formalism_MainNotions_G_Joints_F6_c3
import Theorems.hex_4e.hex_1c.Thm_GlobalTheory_AdIsom_SameAt_conj
import Theorems.hex_5c.hex_80.Thm_GlobalTheory_ArcPointDescent_exists_data
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_f6.hex_f5.Thm_GlobalTheory_CM_NumInh_exists_data
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_8b.hex_e2.Thm_GlobalTheory_FieldPull_exists_data
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_FlagData_exists_data
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_0f.hex_a2.Thm_GlobalTheory_HeckeStdFacts_exists_data
import Theorems.hex_a8.hex_68.Thm_GlobalTheory_Hk3_SplitMatch_exists_data
import Theorems.hex_dd.hex_0a.Thm_GlobalTheory_HolDict_HolFn_conj
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_7f.hex_f5.Thm_GlobalTheory_IsLogBounded_conj
import Theorems.hex_1d.hex_22.Thm_GlobalTheory_KeyKa_KaHol_exists_data
import Theorems.hex_0a.hex_59.Thm_GlobalTheory_LevelPlaces_places
import Theorems.hex_9a.hex_c9.Thm_GlobalTheory_NRows_Inputs_c1
import Theorems.hex_3a.hex_7a.Thm_GlobalTheory_PartDims_places
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_SumHecke_IsoIdem_conj
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_69.hex_85.Thm_GlobalTheory_TrueGeo_ExtConj_conj
import Theorems.hex_38.hex_d5.Thm_GlobalTheory_ZH_PowSec_exists_data
import Theorems.hex_52.hex_1e.Thm_GlobalTheory_isoTransvection_conj
import Theorems.hex_68.hex_c2.Thm_P2M_GlobalTheory_CMPrimeIdele_Comparison__conj_82669e03c325
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
open Formalism.AUTREP (GAf)
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab IsGlobalArtin)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory.LevCmp
open GlobalTheory.TwistChoice (Reading ReadsAt)
noncomputable section
open GlobalTheory GlobalTheory.LevCmp
variable {D : D7}

theorem GlobalTheory.LevCmp.exists_data (hG : IsGalois ℚ ↥D.LL0) (s : D.what₂.places.Pl → D.ntw.Tw) (Q : D.what₂.places.Pl → Finset (PlE D.host))
    (k : D.what₂.places.Pl → ℕ) (ψ₀ : D.what₂.places.Pl → (G D.host.E D.nd.Om →* (D.what₂.LL)ˣ))
    (hs : ∀ v, ∃ b, ReadsAt (s v) b v) (c1 : ∀ v, s (D.what₂.places.conj v) = s v) (c2 : ∀ v, Q (D.what₂.places.conj v) = Q v)
    (c3 : ∀ v, k (D.what₂.places.conj v) = k v) (c4 : ∀ v, ψ₀ (D.what₂.places.conj v) = ψ₀ v)
    (hex : ∀ v b (ρ : Reading (s v) (k v) b v), ∃ ψ : D.ntw.RCG (s v) (Q v) →* (D.ntw.Ok (s v) (k v))ˣ, ρ.Pulls ψ (ψ₀ v)) :
    ∃ (b : D.what₂.places.Pl → Bool) (ρ : ∀ v, Reading (s v) (k v) (b v) v)
      (ψ : ∀ v, D.ntw.RCG (s v) (Q v) →* (D.ntw.Ok (s v) (k v))ˣ), (∀ v, ReadsAt (s v) (b v) v) ∧ (∀ v, (ρ v).Pulls (ψ v) (ψ₀ v)) ∧
      (∀ v, D.what₂.places.conj v ≠ v → b (D.what₂.places.conj v) = !b v) ∧
      ∀ v, twPack D (s (D.what₂.places.conj v)) (b (D.what₂.places.conj v)) (Q (D.what₂.places.conj v)) (k (D.what₂.places.conj v))
        (ψ (D.what₂.places.conj v)) = twPack D (s v) (b v) (Q v) (k v) (ψ v) := by sorry
