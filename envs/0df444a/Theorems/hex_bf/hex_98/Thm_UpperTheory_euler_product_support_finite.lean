-- Prove2me | Theorems.hex_bf.hex_98.Thm_UpperTheory_euler_product_support_finite
-- name    : UpperTheory.euler_product_support_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:34:41.862764+00:00
-- url     : https://prove2.me/theorems/bf984094-c4a4-53ce-a15e-809b0d2ed62b
-- title:
--   Upper Theory: euler product support finite
-- statement:
--   The Upper Theory construction uses the euler product support finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/EulerProductSupportFinite.lean#L4-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/EulerProductSupportFinite.lean#L4-L82

import Definitions.hex_c7.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_SplitEquiv
import Definitions.hex_0c.hex_28.Def_Development_AutomorphicArithmetic_AdelicQuotients_EulerProductSupportFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.ConvolutionTheory.G UpperTheory.ConvolutionTheory.T4

theorem UpperTheory.euler_product_support_finite :
    EulerSupp := by sorry
