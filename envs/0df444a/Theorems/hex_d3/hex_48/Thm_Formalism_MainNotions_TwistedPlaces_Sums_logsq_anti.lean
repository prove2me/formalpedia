-- Prove2me | Theorems.hex_d3.hex_48.Thm_Formalism_MainNotions_TwistedPlaces_Sums_logsq_anti
-- name    : Formalism.MainNotions.TwistedPlaces.Sums.logsq_anti
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:09:23.205026+00:00
-- url     : https://prove2.me/theorems/d348498f-44f6-4335-98e4-37532f5110b7
-- title:
--   Sums: logsq anti
-- statement:
--   The Sums construction uses the logsq anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L244-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L244-L257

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

theorem Formalism.MainNotions.TwistedPlaces.Sums.logsq_anti {u Y : ℝ} (hY : 3 ≤ Y) (hu : Y ≤ u) :
    Real.log u / u ^ 2 ≤ Real.log Y / Y ^ 2 := by sorry
