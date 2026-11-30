-- Prove2me | Theorems.hex_6e.hex_c1.Thm_Formalism_MainNotions_TwistedPlaces_Sums_log_ge_one_of_three
-- name    : Formalism.MainNotions.TwistedPlaces.Sums.log_ge_one_of_three
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:08:56.06423+00:00
-- url     : https://prove2.me/theorems/6ec1f419-cc5d-5b2e-bd59-c54840d4f21b
-- title:
--   Sums: log ge one of three
-- statement:
--   The Sums construction uses the log ge one of three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L238-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L238-L242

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

theorem Formalism.MainNotions.TwistedPlaces.Sums.log_ge_one_of_three {Y : ℝ} (hY : 3 ≤ Y) : 1 ≤ Real.log Y := by sorry
