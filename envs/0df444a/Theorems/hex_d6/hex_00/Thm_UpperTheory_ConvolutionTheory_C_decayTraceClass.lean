-- Prove2me | Theorems.hex_d6.hex_00.Thm_UpperTheory_ConvolutionTheory_C_decayTraceClass
-- name    : UpperTheory.ConvolutionTheory.C.decayTraceClass
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:47:25.638556+00:00
-- url     : https://prove2.me/theorems/d6003b78-6b41-548b-a9c3-b5fa67cec2df
-- title:
--   C: decay Trace Class
-- statement:
--   The C construction uses the decay Trace Class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/DecayTraceClass.lean#L50-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/DecayTraceClass.lean#L50-L63

import Definitions.hex_7b.hex_11.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_DecayTraceClassAlt
import Definitions.hex_74.hex_f6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_DecayTraceClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum PositivityTheory.Rg.Tf.Core UpperTheory.ConvolutionTheory.C

theorem UpperTheory.ConvolutionTheory.C.decayTraceClass :
    UpperTheory.ConvolutionTheory.C.DecayTraceClass := by sorry
