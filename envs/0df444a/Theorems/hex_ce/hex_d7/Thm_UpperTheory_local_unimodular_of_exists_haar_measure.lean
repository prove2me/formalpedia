-- Prove2me | Theorems.hex_ce.hex_d7.Thm_UpperTheory_local_unimodular_of_exists_haar_measure
-- name    : UpperTheory.local_unimodular_of_exists_haar_measure
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:34:43.85814+00:00
-- url     : https://prove2.me/theorems/ced72618-fadb-430e-be02-34ebb48c7880
-- title:
--   Upper Theory: local unimodular of exists haar measure
-- statement:
--   The Upper Theory construction uses the local unimodular of exists haar measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/LocalUnimodularOfExistsHaarMeasure.lean#L22-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/LocalUnimodularOfExistsHaarMeasure.lean#L22-L61

import Definitions.hex_c7.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_SplitEquiv
import Definitions.hex_8b.hex_cb.Def_Development_AutomorphicArithmetic_AdelicQuotients_LocalUnimodularOfExistsHaarMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.ConvolutionTheory.G UpperTheory.ConvolutionTheory.T4
open MeasureTheory
open scoped ENNReal Pointwise

theorem UpperTheory.local_unimodular_of_exists_haar_measure :
    HaarEx → UniLoc := by sorry
