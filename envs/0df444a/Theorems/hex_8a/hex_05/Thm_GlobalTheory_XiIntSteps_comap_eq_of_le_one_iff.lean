-- Prove2me | Theorems.hex_8a.hex_05.Thm_GlobalTheory_XiIntSteps_comap_eq_of_le_one_iff
-- name    : GlobalTheory.XiIntSteps.comap_eq_of_le_one_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:42:04.994837+00:00
-- url     : https://prove2.me/theorems/8a055648-fc53-58a6-a29e-7bd21b5524d6
-- title:
--   Xi Int Steps: comap eq of le one iff
-- statement:
--   The Xi Int Steps construction uses the comap eq of le one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContainsRayFieldOfRayIn.lean#L46-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContainsRayFieldOfRayIn.lean#L46-L60

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistSeries
import Definitions.hex_d4.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAuxiliarySquarefreeLevelTwistPlaces
import Definitions.hex_3a.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesRay
import Definitions.hex_91.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSelfDualLatticeIffIntegralFrameMatricesHalf
import Definitions.hex_91.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelCoverFormsMulComponentFunctionStatement
import Definitions.hex_00.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaWeilTwist
import Definitions.hex_f5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTwistHeckeCharacter
import Definitions.hex_99.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TameHeckeCharTrivialOnFiniteUnitsCongOne
import Definitions.hex_ba.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChangeOfSplittingPair
import Definitions.hex_c8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnitaryAdelicCharOfHeckeChar
import Definitions.hex_17.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharacterQuotientValuesInEmbeddingField
import Definitions.hex_df.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRayFieldEmbedding
import Definitions.hex_f7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsComplexLinearExtensionCoefficientMap
import Definitions.hex_7b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvPlaceNormProductMemCoefficientRing
import Definitions.hex_80.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PlaceInUnique
import Definitions.hex_aa.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPlaceOfValuationRing
import Definitions.hex_ee.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContainsRayFieldOfRayIn
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_91.hex_a3.Thm_GlobalTheory_TwistIndex_Reads_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.FWT
  Formalism.IndefR.Links IsDedekindDomain NumberField GlobalTheory.ExportSeries Formalism.L2.Pj GlobalTheory.CoverRead GlobalTheory.IndefiniteRowSideFullHecke.RationalRayLevels GlobalTheory.SeriesTie
  GlobalTheory.SeriesTie.UnivRat
open Formalism.L2.Host (embLL0)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.XiIntSteps

theorem GlobalTheory.XiIntSteps.comap_eq_of_le_one_iff {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (φ : K →+* L)
    (p : HeightOneSpectrum (𝓞 K)) (la : HeightOneSpectrum (𝓞 L))
    (h : ∀ x : K, la.valuation L (φ x) ≤ 1 ↔ p.valuation K x ≤ 1) :
    la.asIdeal.comap (RingOfIntegers.mapRingHom φ) = p.asIdeal := by sorry
