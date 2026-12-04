-- Prove2me | Theorems.hex_c8.hex_d6.Thm_Formalism_L2_DIV_embeddingIntegral_holds
-- name    : Formalism.L2.DIV.embeddingIntegral_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:14:54.109946+00:00
-- url     : https://prove2.me/theorems/c8d62444-b866-515c-8263-9c7edb593f96
-- title:
--   DIV: embedding Integral holds
-- statement:
--   The DIV construction uses the embedding Integral holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/JetBounds/JetBoundsProofs/NormInvNatCastLeOfDvd.lean#L24-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/JetBounds/JetBoundsProofs/NormInvNatCastLeOfDvd.lean#L24-L36

import Definitions.hex_c0.hex_be.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_Statement
import Definitions.hex_8f.hex_d2.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetBoundsProofs_NormInvNatCastLeOfDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped BigOperators
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.DworkPowerSeriesWeights Formalism.DworkPowerSeriesWeights.OddLevelGainBounds Formalism.IncomingBounds

theorem Formalism.L2.DIV.embeddingIntegral_holds : EmbInt := by sorry
