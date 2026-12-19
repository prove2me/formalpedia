-- Prove2me | Theorems.hex_8a.hex_ca.Thm_UpperTheory_ConvolutionTheory_T_splitMatch
-- name    : UpperTheory.ConvolutionTheory.T.splitMatch
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T02:49:16.061502+00:00
-- url     : https://prove2.me/theorems/8aca46d4-0af7-5c12-a8ff-e8359510c63c
-- title:
--   T: split Match
-- statement:
--   The T construction uses the split Match property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TraceSplitting/SplitMatch.lean#L210-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TraceSplitting/SplitMatch.lean#L210-L281

import Mathlib
import Definitions.hex_57.hex_83.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_SplitStable
import Definitions.hex_4a.hex_21.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_MatchProd
import Definitions.hex_22.hex_97.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_SplitLoc
import Definitions.hex_eb.hex_84.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_MatchOne
import Definitions.hex_f8.hex_99.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_QuotLin
import Definitions.hex_76.hex_d8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_SplitMatch
import Theorems.hex_5e.hex_6f.Thm_Formalism_FourierDecayAlt_P_LEx1_L1
import Theorems.hex_ff.hex_81.Thm_Formalism_FourierDecayAlt_P_LEx2_L1
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Global GroundTheory.Global.SemiLocal
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.L1
open scoped Classical

theorem UpperTheory.ConvolutionTheory.T.splitMatch :
    UpperTheory.ConvolutionTheory.T.SplitMatch := by sorry
