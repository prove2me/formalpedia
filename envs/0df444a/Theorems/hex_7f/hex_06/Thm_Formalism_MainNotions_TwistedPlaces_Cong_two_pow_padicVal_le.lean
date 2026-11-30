-- Prove2me | Theorems.hex_7f.hex_06.Thm_Formalism_MainNotions_TwistedPlaces_Cong_two_pow_padicVal_le
-- name    : Formalism.MainNotions.TwistedPlaces.Cong.two_pow_padicVal_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:03:06.417227+00:00
-- url     : https://prove2.me/theorems/7f061baf-9a17-4e41-a685-fc86f721ff73
-- title:
--   Cong: two pow padic Val le
-- statement:
--   The Cong construction uses the two pow padic Val le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L504-L505
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L504-L505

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

theorem Formalism.MainNotions.TwistedPlaces.Cong.two_pow_padicVal_le (o : ℕ) (ho : 0 < o) : 2 ^ padicValNat 2 o ≤ o := by sorry
