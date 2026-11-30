-- Prove2me | Theorems.hex_77.hex_97.Thm_UpperTheory_adelicGL_split_equiv
-- name    : UpperTheory.adelicGL_split_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:33:29.661133+00:00
-- url     : https://prove2.me/theorems/77973916-f69d-5159-8e45-d652b784fd07
-- title:
--   Upper Theory: adelic GL split equiv
-- statement:
--   The Upper Theory construction uses the adelic GL split equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/AdelicGLSplitEquiv.lean#L4-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/AdelicGLSplitEquiv.lean#L4-L38

import Definitions.hex_c7.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_SplitEquiv
import Definitions.hex_b5.hex_4f.Def_Development_AutomorphicArithmetic_AdelicQuotients_AdelicGLSplitEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.ConvolutionTheory.G UpperTheory.ConvolutionTheory.T4

theorem UpperTheory.adelicGL_split_equiv :
    SplitEquiv := by sorry
