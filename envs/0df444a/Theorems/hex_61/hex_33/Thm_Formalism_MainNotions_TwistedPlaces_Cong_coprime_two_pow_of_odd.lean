-- Prove2me | Theorems.hex_61.hex_33.Thm_Formalism_MainNotions_TwistedPlaces_Cong_coprime_two_pow_of_odd
-- name    : Formalism.MainNotions.TwistedPlaces.Cong.coprime_two_pow_of_odd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:07:37.524801+00:00
-- url     : https://prove2.me/theorems/6133fd1a-5c5d-48d6-b3e7-6b149a59d848
-- title:
--   Cong: coprime two pow of odd
-- statement:
--   The Cong construction uses the coprime two pow of odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L357-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L357-L360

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

theorem Formalism.MainNotions.TwistedPlaces.Cong.coprime_two_pow_of_odd (K : ℕ) (g : ℤ) (hg : Odd g) : IsCoprime ((2:ℤ) ^ K) g := by sorry
