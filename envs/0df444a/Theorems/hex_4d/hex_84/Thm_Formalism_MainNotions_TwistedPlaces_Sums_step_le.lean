-- Prove2me | Theorems.hex_4d.hex_84.Thm_Formalism_MainNotions_TwistedPlaces_Sums_step_le
-- name    : Formalism.MainNotions.TwistedPlaces.Sums.step_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:09:15.703445+00:00
-- url     : https://prove2.me/theorems/4d840cb3-f1b0-4ae6-9db5-0870fbebf0d8
-- title:
--   Sums: step le
-- statement:
--   The Sums construction uses the step le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L108-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L108-L124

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

theorem Formalism.MainNotions.TwistedPlaces.Sums.step_le (u M : ℝ) (hu : 1 ≤ u) (hM : 1 ≤ M) :
    Real.log (u + M) / (u + M) ^ 2 ≤ (frobeniusStickelbergerDetMulSigmaCube u - frobeniusStickelbergerDetMulSigmaCube (u + M)) / M := by sorry
