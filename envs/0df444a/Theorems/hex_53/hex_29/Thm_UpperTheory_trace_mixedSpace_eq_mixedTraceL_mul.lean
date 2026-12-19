-- Prove2me | Theorems.hex_53.hex_29.Thm_UpperTheory_trace_mixedSpace_eq_mixedTraceL_mul
-- name    : UpperTheory.trace_mixedSpace_eq_mixedTraceL_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:37:23.365691+00:00
-- url     : https://prove2.me/theorems/53294b7e-3eae-5346-abf0-ddf860fd14da
-- title:
--   Upper Theory: trace mixed Space eq mixed Trace L mul
-- statement:
--   The Upper Theory construction uses the trace mixed Space eq mixed Trace L mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/TraceMixedSpaceEqMixedTraceLMul.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/TraceMixedSpaceEqMixedTraceLMul.lean#L17-L22

import Definitions.hex_0f.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspidalMultiplicityOneTotallyComplex
import Definitions.hex_62.hex_4a.Def_Development_AutomorphicArithmetic_TwistedTraces_TraceMixedSpaceEqMixedTraceLMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C Polynomial Topology

theorem UpperTheory.trace_mixedSpace_eq_mixedTraceL_mul :
    ∀ (K : Type) [Field K] [NumberField K] (x : NumberField.mixedEmbedding.mixedSpace K), Algebra.trace ℝ (NumberField.mixedEmbedding.mixedSpace K) x = mixedTraceL K (x * ((fun _ => (1 : ℝ)), (fun _ => (2 : ℂ)))) := by sorry
