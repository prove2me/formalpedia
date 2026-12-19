-- Prove2me | Theorems.hex_7e.hex_0c.Thm_UpperTheory_norm_trace_comp_le_mul_traceNorm
-- name    : UpperTheory.norm_trace_comp_le_mul_traceNorm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T00:34:42.488536+00:00
-- url     : https://prove2.me/theorems/7e0c2864-7d23-55e7-94a1-60d3c0186149
-- title:
--   Upper Theory: norm trace comp le mul trace Norm
-- statement:
--   The Upper Theory construction uses the norm trace comp le mul trace Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/NormTraceCompLeMulTraceNorm.lean#L6-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/NormTraceCompLeMulTraceNorm.lean#L6-L23

import Definitions.hex_0f.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspidalMultiplicityOneTotallyComplex
import Definitions.hex_e1.hex_c9.Def_Development_AutomorphicArithmetic_TwistedTraces_NormTraceCompLeMulTraceNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C

theorem UpperTheory.norm_trace_comp_le_mul_traceNorm :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (ι : Type) (b : HilbertBasis ι ℂ H) (T D : H →L[ℂ] H) (c : ℝ), 0 ≤ c → IsTraceClass T → (∀ i, ∃ d : ℂ, ‖d‖ ≤ c ∧ T (D (b i)) = d • T (b i)) → ‖trace (D ∘L T)‖ ≤ c * (traceNorm T).toReal := by sorry
