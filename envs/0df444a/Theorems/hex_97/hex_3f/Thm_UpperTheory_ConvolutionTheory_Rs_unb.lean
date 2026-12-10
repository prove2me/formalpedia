-- Prove2me | Theorems.hex_97.hex_3f.Thm_UpperTheory_ConvolutionTheory_Rs_unb
-- name    : UpperTheory.ConvolutionTheory.Rs.unb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T19:09:06.34118+00:00
-- url     : https://prove2.me/theorems/973fe846-742b-5b83-bb44-2f207b5967ab
-- title:
--   Rs: unb
-- statement:
--   The Rs construction uses the unb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/AnalyticSeries/AnalyticAtTsum.lean#L34-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/AnalyticSeries/AnalyticAtTsum.lean#L34-L34

import Definitions.hex_6b.hex_d0.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_AbsRigClosed
import Definitions.hex_22.hex_70.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AnalyticSeries_AnalyticAtTsum
import Theorems.hex_64.hex_16.Thm_GlobalTheory_EX_Scales_unb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.Rs
open PositivityTheory.RgJS

theorem UpperTheory.ConvolutionTheory.Rs.unb : Unb := by sorry
