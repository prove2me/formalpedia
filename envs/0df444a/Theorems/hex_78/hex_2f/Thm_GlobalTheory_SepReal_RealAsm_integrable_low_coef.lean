-- Prove2me | Theorems.hex_78.hex_2f.Thm_GlobalTheory_SepReal_RealAsm_integrable_low_coef
-- name    : GlobalTheory.SepReal.RealAsm.integrable_low_coef
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:24:47.045277+00:00
-- url     : https://prove2.me/theorems/782f471e-82dd-53ac-881f-931bccb2fef2
-- title:
--   Real Asm: integrable low coef
-- statement:
--   The Real Asm construction uses the integrable low coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealInputOfBranching.lean#L66-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealInputOfBranching.lean#L66-L77

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_31.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DKerHasCompactSupport
import Definitions.hex_45.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesLowestKTypeUnitUnitaryFormalDegreeStatement
import Definitions.hex_6d.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryStabiliserEmbeddingNormLawsStatement
import Definitions.hex_1e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BoostDecompositionNormBoundOfEmbeddingLawsStatement
import Definitions.hex_00.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VolumeOfBallBoundStatement
import Definitions.hex_e8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegativeNormPowerIntegrableOfBallVolumeStatement
import Definitions.hex_a7.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FoldOfEmbeddingLaws
import Definitions.hex_a7.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryNearIdentityEqExpLogBoundStatement
import Definitions.hex_96.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKtypeCoefficientExplicitPowerDecayStatement
import Definitions.hex_a3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypeLieWordNormBoundStatement
import Definitions.hex_f9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FormalDegreeLeOfNeighbourhoodVolumeStatement
import Definitions.hex_90.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FormalDegreeLoweringWeightRatioLeStatement
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoefficientProjection
import Definitions.hex_db.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProjectionSmooth
import Definitions.hex_52.hex_60.Def_CompanionTheory_AutomorphicTheory_PieriRules_InfinitesimalCharacterDiscreteSeries
import Definitions.hex_8c.hex_0e.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_ZuckermanGapSmall
import Definitions.hex_0d.hex_03.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorDecompositionInjectiveParameters
import Definitions.hex_3d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CayleyExistsAndAny
import Definitions.hex_19.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrepDiscreteSeriesSum
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepDualStandardUnitaryRepStatement
import Definitions.hex_0c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DualTensorCayleyWeighted
import Definitions.hex_45.hex_94.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigZeroCayleyA
import Definitions.hex_48.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SplitCasimirEigenvalueOnDualTensorSummand
import Definitions.hex_08.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliComatrixPicksSplitCasimirEigencomponent
import Definitions.hex_ee.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumMinorBlockLinearMapIntertwine
import Definitions.hex_f7.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliOperatorOnUnitaryCoefficientEqDerived
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfInnerSmooth
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslateCoefficientIntegralBoundsOfUnitaryLawsStatement
import Definitions.hex_a4.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslateCoefficientDerivativeIntegralBoundsOfLaStatement
import Definitions.hex_ad.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealInputOfBranching
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
noncomputable section
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.RealAsm
variable {m : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem GlobalTheory.SepReal.RealAsm.integrable_low_coef (hD : DecPow) (hI : PowInt) {n : ℕ} (ε : Fin n → Bool) (lam : Fin n → ℝ) (B : ℝ) (hn : 3 ≤ n)
    (hl : IsHCParam lam) (hg : GapAtLeast ε lam (1000 * (n : ℝ) ^ 3)) (hB : ∀ a, |lam a| ≤ B)
    (σ : Mat n → (H →L[ℂ] H)) (hσ : IsDS ε lam σ) (w : H) (hw : IsLowUnit ε lam σ w) :
    Integrable (fun h : UJ ε => ⟪w, σ (umat h) w⟫_ℂ) (muG ε) := by sorry
