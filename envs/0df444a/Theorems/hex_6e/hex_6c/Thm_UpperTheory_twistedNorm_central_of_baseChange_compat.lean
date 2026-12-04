-- Prove2me | Theorems.hex_6e.hex_6c.Thm_UpperTheory_twistedNorm_central_of_baseChange_compat
-- name    : UpperTheory.twistedNorm_central_of_baseChange_compat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:03:18.591607+00:00
-- url     : https://prove2.me/theorems/6e6ca4a0-f2c7-5f50-a5fb-0b4cb0265eee
-- title:
--   Upper Theory: twisted Norm central of base Change compat
-- statement:
--   The Upper Theory construction uses the twisted Norm central of base Change compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/TwistedNormCentralOfBaseChangeCompat.lean#L20-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/TwistedNormCentralOfBaseChangeCompat.lean#L20-L43

import Definitions.hex_5b.hex_f8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_SelmerRankBoundLaurent
import Definitions.hex_58.hex_d3.Def_Development_AutomorphicArithmetic_AdelicQuotients_TwistedNormCentralOfBaseChangeCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory.G UpperTheory.ConvolutionTheory.T4

theorem UpperTheory.twistedNorm_central_of_baseChange_compat :
    Compat → CentLoc → CentBC → ZNorm := by sorry
