-- Prove2me | Theorems.hex_81.hex_11.Thm_GlobalTheory_NearElement_radius_bounds
-- name    : GlobalTheory.NearElement.radius_bounds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:56:33.325776+00:00
-- url     : https://prove2.me/theorems/8111c299-60c2-5cdb-af81-20e3f444c7d9
-- title:
--   Near Element: radius bounds
-- statement:
--   The Near Element construction uses the radius bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ConjPowOfMulEqOne.lean#L71-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ConjPowOfMulEqOne.lean#L71-L91

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_db.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LamXEquivariant
import Definitions.hex_a6.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentOfTracePowEqSize
import Definitions.hex_e2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RingOfIntegersEqZeroOfNatCastDvdOfNormEmbeddingL
import Definitions.hex_8a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormExpSubOneLeExpNorm
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_88.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsIntegralOfLeftEigenvectorOfLattice
import Definitions.hex_ee.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatUnipMapMulVec
import Definitions.hex_1b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConjPowOfMulEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.NearElement

theorem GlobalTheory.NearElement.radius_bounds (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1 / 10 ^ 5) (n f : ℝ) (hn : 1 ≤ n) (hf : 1 ≤ f) :
    n * (c / (n ^ 8 * f ^ 2)) ≤ 1 / 4 ∧ 3 * Real.sqrt (n * (c / (n ^ 8 * f ^ 2))) < 1 / 4 ∧
      ∀ q : ℝ, 0 ≤ q → q ^ 2 ≤ n → 3 * Real.sqrt (n * (c / (n ^ 8 * f ^ 2))) * q * n * f ≤ 1 / 100 := by sorry
