-- Prove2me | Theorems.hex_84.hex_05.Thm_GlobalTheory_T_smooth_continuous_convolution_realPointsUnitary
-- name    : GlobalTheory.T.smooth_continuous_convolution_realPointsUnitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:50:08.503464+00:00
-- url     : https://prove2.me/theorems/8405e111-a37f-5ff7-98f3-6ecfc81acbe4
-- title:
--   T: smooth continuous convolution real Points Unitary
-- statement:
--   The T construction uses the smooth continuous convolution real Points Unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmoothContinuousConvolutionRealPointsUnitaryStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmoothContinuousConvolutionRealPointsUnitaryStatement.lean#L9-L10

import Mathlib
import Definitions.hex_17.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothContinuousConvolutionRealPointsUnitary
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_0d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothContinuousConvolutionRealPointsUnitaryStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.smooth_continuous_convolution_realPointsUnitary : ∀ (I : AutInst) (a F : I.Ginf → ℂ), SmoothInf I a → HasCompactSupport a → LocallyIntegrable F (muInf I) → SmoothInf I (fun y => ∫ g, F g * a (y⁻¹ * g) ∂(muInf I)) ∧ Continuous (fun y => ∫ g, F g * a (y⁻¹ * g) ∂(muInf I)) := by sorry
