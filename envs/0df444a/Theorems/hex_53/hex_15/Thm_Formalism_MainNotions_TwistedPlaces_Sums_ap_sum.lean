-- Prove2me | Theorems.hex_53.hex_15.Thm_Formalism_MainNotions_TwistedPlaces_Sums_ap_sum
-- name    : Formalism.MainNotions.TwistedPlaces.Sums.ap_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:08:34.156058+00:00
-- url     : https://prove2.me/theorems/53150181-1a8b-4d06-be4b-810c669aaa96
-- title:
--   Sums: ap sum
-- statement:
--   The Sums construction uses the ap sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L144-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L144-L186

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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces Formalism.MainNotions.TwistedPlaces.Sums
open Real Finset

theorem Formalism.MainNotions.TwistedPlaces.Sums.ap_sum (S : Finset ℕ) (u0 M : ℕ) (hu : 1 ≤ u0) (hM : 1 ≤ M)
    (hS : ∀ l ∈ S, ∃ j : ℕ, l = u0 + j * M) :
    ∑ l ∈ S, Real.log l / (l : ℝ) ^ 2 ≤ Real.log u0 / (u0 : ℝ) ^ 2 + frobeniusStickelbergerDetMulSigmaCube u0 / M := by sorry
