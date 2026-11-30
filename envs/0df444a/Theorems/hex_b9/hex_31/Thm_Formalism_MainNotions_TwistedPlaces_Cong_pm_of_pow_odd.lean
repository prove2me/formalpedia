-- Prove2me | Theorems.hex_b9.hex_31.Thm_Formalism_MainNotions_TwistedPlaces_Cong_pm_of_pow_odd
-- name    : Formalism.MainNotions.TwistedPlaces.Cong.pm_of_pow_odd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:09:01.864198+00:00
-- url     : https://prove2.me/theorems/b9315ebd-4ed2-51d3-9aa0-e8f7c7359ea0
-- title:
--   Cong: pm of pow odd
-- statement:
--   The Cong construction uses the pm of pow odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L379-L391
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L379-L391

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

theorem Formalism.MainNotions.TwistedPlaces.Cong.pm_of_pow_odd (K : ℕ) (x : ℤ) (hx : Odd x) (m : ℕ) (hm : Odd m)
    (h : (2:ℤ) ^ K ∣ x ^ m - 1 ∨ (2:ℤ) ^ K ∣ x ^ m + 1) :
    (2:ℤ) ^ K ∣ x - 1 ∨ (2:ℤ) ^ K ∣ x + 1 := by sorry
