-- Prove2me | Theorems.hex_8e.hex_02.Thm_UpperTheory_Reformulated_B_Gla1_haar_const_of_haar_exists
-- name    : UpperTheory.Reformulated.B.Gla1.haar_const_of_haar_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:33:12.993585+00:00
-- url     : https://prove2.me/theorems/8e027a47-04ea-41f8-94e7-a6b73b5e51a1
-- title:
--   Gla1: haar const of haar exists
-- statement:
--   The Gla1 construction uses the haar const of haar exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/HaarConstOfHaarExists.lean#L5-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/HaarConstOfHaarExists.lean#L5-L19

import Mathlib
import Definitions.hex_c7.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_SplitEquiv
import Definitions.hex_bd.hex_3c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RestrictedProductMeasureSet
import Definitions.hex_b3.hex_71.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HaarConstOfHaarExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Gla1.haar_const_of_haar_exists :
    UpperTheory.ConvolutionTheory.T4.HaarEx → UpperTheory.ConvolutionTheory.T4.HaarConst := by sorry
