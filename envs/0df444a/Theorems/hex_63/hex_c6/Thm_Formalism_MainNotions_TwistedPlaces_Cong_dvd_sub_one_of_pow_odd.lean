-- Prove2me | Theorems.hex_63.hex_c6.Thm_Formalism_MainNotions_TwistedPlaces_Cong_dvd_sub_one_of_pow_odd
-- name    : Formalism.MainNotions.TwistedPlaces.Cong.dvd_sub_one_of_pow_odd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:09:10.660674+00:00
-- url     : https://prove2.me/theorems/63c6fa82-fc5a-4382-9121-6c5499bcfcf2
-- title:
--   Cong: dvd sub one of pow odd
-- statement:
--   The Cong construction uses the dvd sub one of pow odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L372-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L372-L377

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

theorem Formalism.MainNotions.TwistedPlaces.Cong.dvd_sub_one_of_pow_odd (K : ℕ) (x : ℤ) (hx : Odd x) (m : ℕ) (hm : Odd m)
    (h : (2:ℤ) ^ K ∣ x ^ m - 1) : (2:ℤ) ^ K ∣ x - 1 := by sorry
