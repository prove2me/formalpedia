-- Prove2me | Theorems.hex_78.hex_7e.Thm_Formalism_MainNotions_TwistedPlaces_Sums_tele_le
-- name    : Formalism.MainNotions.TwistedPlaces.Sums.tele_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:09:18.527565+00:00
-- url     : https://prove2.me/theorems/787e759e-ab9e-467b-b84f-f077c6859696
-- title:
--   Sums: tele le
-- statement:
--   The Sums construction uses the tele le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L126-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L126-L142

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

theorem Formalism.MainNotions.TwistedPlaces.Sums.tele_le (u M : ℝ) (hu : 1 ≤ u) (hM : 1 ≤ M) (J : ℕ) :
    ∑ j ∈ Finset.range J, Real.log (u + ((j : ℝ) + 1) * M) / (u + ((j : ℝ) + 1) * M) ^ 2 ≤
      (frobeniusStickelbergerDetMulSigmaCube u - frobeniusStickelbergerDetMulSigmaCube (u + (J : ℝ) * M)) / M := by sorry
