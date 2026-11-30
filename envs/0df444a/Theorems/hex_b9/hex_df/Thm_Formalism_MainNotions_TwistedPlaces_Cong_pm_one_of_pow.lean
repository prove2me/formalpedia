-- Prove2me | Theorems.hex_b9.hex_df.Thm_Formalism_MainNotions_TwistedPlaces_Cong_pm_one_of_pow
-- name    : Formalism.MainNotions.TwistedPlaces.Cong.pm_one_of_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:02:51.94813+00:00
-- url     : https://prove2.me/theorems/b9df1230-3bc7-4a0e-b813-a58dc3ab1426
-- title:
--   Cong: pm one of pow
-- statement:
--   The Cong construction uses the pm one of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L461-L502
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L461-L502

import Mathlib
import Definitions.hex_bb.hex_a0.Def_Development_AutomorphicArithmetic_ResidueCharacters_SumLogDivSqModPmOneLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces Formalism.MainNotions.TwistedPlaces.Cong

theorem Formalism.MainNotions.TwistedPlaces.Cong.pm_one_of_pow (K l o : ℕ) (hl : Odd l) (ho : 0 < o)
    (h : (l : ZMod (2 ^ K)) ^ o = 1 ∨ (l : ZMod (2 ^ K)) ^ o = -1) :
    l % 2 ^ (K - padicValNat 2 o) = 1 ∨ l % 2 ^ (K - padicValNat 2 o) = 2 ^ (K - padicValNat 2 o) - 1 := by sorry
