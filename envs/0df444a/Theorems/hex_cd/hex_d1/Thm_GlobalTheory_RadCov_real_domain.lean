-- Prove2me | Theorems.hex_cd.hex_d1.Thm_GlobalTheory_RadCov_real_domain
-- name    : GlobalTheory.RadCov.real_domain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:46:21.584395+00:00
-- url     : https://prove2.me/theorems/cdd1446c-24bf-53f8-9d93-7d42a64f6148
-- title:
--   Rad Cov: real domain
-- statement:
--   The Rad Cov construction uses the real domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentRadicalIntegralPointsCovolume.lean#L46-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentRadicalIntegralPointsCovolume.lean#L46-L109

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_fc.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeLeProdLayersUnipotentStatement
import Definitions.hex_3c.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTraceOne
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_32.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSelfDualFlagOfSaturatedIsotropicFlagStatement
import Definitions.hex_6f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualHermitianFlagPieceHeightsStatement
import Definitions.hex_00.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualHermitianFlagAtComplexEmbeddingStatement
import Definitions.hex_2f.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ComplexFlagAtEmbeddingFrameFinrankAndLowersStatement
import Definitions.hex_15.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnipotentRadicalEqLoweringStatement
import Definitions.hex_b8.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinrankMatricesLoweringFiltrationByEqSuccAddStatement
import Definitions.hex_ab.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBlockFrameOfComplexFlagStatement
import Definitions.hex_74.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSkewOrthonormalBasisAdaptedFiltrationStatement
import Definitions.hex_c1.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealComplexSpanOrthonormalSkewFamilyStatement
import Definitions.hex_80.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryLayerCoordsToBlocksStatement
import Definitions.hex_ee.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumePiLatticeUnitaryCoordinatesStatement
import Definitions.hex_6d.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HomLatticeCovolumeEmbeddingFamilyStatement
import Definitions.hex_f0.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBiorthogonalFrameOfSaturatedFlagStatement
import Definitions.hex_cd.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BiorthogonalBlockFramesTriangularStatement
import Definitions.hex_7a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalBlockFrameLocalSplitStatement
import Definitions.hex_20.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HeightFlagPieceTriangularFrameStatement
import Definitions.hex_c1.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSkewIntegerNormCoprimePrimeStatement
import Definitions.hex_af.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConjStableLatticeRealImagCovolumeLeStatement
import Definitions.hex_e9.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ZlatticeCovolumeEqOfCoprimeScalarsStatement
import Definitions.hex_56.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryLeadingTermOfSkewLayerStatement
import Definitions.hex_77.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdjointMemAndExistsIntegralPointStatement
import Definitions.hex_3c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegralPointsAlgebraSubgroupStatement
import Definitions.hex_c4.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EmbeddingsMatchInfinitePlacesAutInstanceStatement
import Definitions.hex_40.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnipotentDimEqSumPairsStatement
import Definitions.hex_21.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdLayerHeightQuotientsEqSqStatement
import Definitions.hex_38.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalIntegralPointsCovolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
noncomputable section
open GlobalTheory GlobalTheory.RadCov

theorem GlobalTheory.RadCov.real_domain (E : Type) [Field E] [NumberField E] [StarRing E] (hE : Formalism.HermitianLatticesTheory.IsCMUnram E)
    (ι κ : Type) [Fintype ι] [Fintype κ] (φ : ι → E →+* ℂ)
    (hφ : Function.Bijective (fun v => InfinitePlace.mk (φ v))) (L : Submodule ℤ (ι → κ → ℂ))
    [DiscreteTopology L] [IsZLattice ℝ L]
    (hO : ∀ x : 𝓞 E, ∀ z ∈ L, (fun v i => φ v (x : E) * z v i) ∈ L)
    (hc : ∀ z ∈ L, (fun v i => starRingEnd ℂ (z v i)) ∈ L) :
    ∃ D : Set (ι → κ → ℝ), MeasurableSet D ∧
      (∀ x, ∃ y : ι → κ → ℝ, (fun v i => (y v i : ℂ)) ∈ L ∧ y + x ∈ D) ∧
      volume D ≤ ENNReal.ofReal
        (Real.sqrt (2 ^ (Fintype.card ι * Fintype.card κ) * ZLattice.covolume L volume)) := by sorry
