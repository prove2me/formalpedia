-- Prove2me | Theorems.hex_82.hex_51.Thm_UpperTheory_Zero_LLC_CharacterSumPairs_bd_three
-- name    : UpperTheory.Zero.LLC.CharacterSumPairs.bd_three
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:25:33.952345+00:00
-- url     : https://prove2.me/theorems/8251337d-ad04-4eff-a7ed-f0d4eaed6cbb
-- title:
--   Character Sum Pairs: bd three
-- statement:
--   The Character Sum Pairs construction uses the bd three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/PinNum.lean#L82-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/PinNum.lean#L82-L82

import Mathlib
import Definitions.hex_bb.hex_54.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PinNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open UpperTheory UpperTheory.Zero UpperTheory.Zero.LLC UpperTheory.Zero.LLC.CharacterSumPairs

theorem UpperTheory.Zero.LLC.CharacterSumPairs.bd_three (g : ℕ) : bd g 3 = g - 1 := by sorry
