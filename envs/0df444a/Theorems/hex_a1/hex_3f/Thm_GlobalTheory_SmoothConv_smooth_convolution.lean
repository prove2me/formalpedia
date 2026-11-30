-- Prove2me | Theorems.hex_a1.hex_3f.Thm_GlobalTheory_SmoothConv_smooth_convolution
-- name    : GlobalTheory.SmoothConv.smooth_convolution
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:12:21.875665+00:00
-- url     : https://prove2.me/theorems/a13f9df5-2edc-456f-bdc2-a022f4ca492e
-- title:
--   Smooth Conv: smooth convolution
-- statement:
--   The Smooth Conv construction uses the smooth convolution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmoothContinuousConvolutionRealPointsUnitary.lean#L323-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmoothContinuousConvolutionRealPointsUnitary.lean#L323-L326

import Mathlib
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_47.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContDiffExtensionOfIsClosed
import Definitions.hex_17.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothContinuousConvolutionRealPointsUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SmoothConv
variable (I : AutInst)

theorem GlobalTheory.SmoothConv.smooth_convolution : ∀ (I : AutInst) (a F : I.Ginf → ℂ), SmoothInf I a → HasCompactSupport a →
    LocallyIntegrable F (muInf I) → SmoothInf I (fun y => ∫ g, F g * a (y⁻¹ * g) ∂(muInf I)) ∧
      Continuous (fun y => ∫ g, F g * a (y⁻¹ * g) ∂(muInf I)) := by sorry
