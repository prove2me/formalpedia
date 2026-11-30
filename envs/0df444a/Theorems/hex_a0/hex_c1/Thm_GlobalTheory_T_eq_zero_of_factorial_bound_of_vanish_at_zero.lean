-- Prove2me | Theorems.hex_a0.hex_c1.Thm_GlobalTheory_T_eq_zero_of_factorial_bound_of_vanish_at_zero
-- name    : GlobalTheory.T.eq_zero_of_factorial_bound_of_vanish_at_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:23:26.076763+00:00
-- url     : https://prove2.me/theorems/a0c17b46-08d7-57ac-a404-3aadd5d7c6b2
-- title:
--   T: eq zero of factorial bound of vanish at zero
-- statement:
--   The T construction uses the eq zero of factorial bound of vanish at zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqZeroOfFactorialBoundStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqZeroOfFactorialBoundStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ad.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfFactorialBound
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_93.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfFactorialBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eq_zero_of_factorial_bound_of_vanish_at_zero : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℕ → ℝ → E) (C ρ : ℝ), 0 ≤ C → 0 < ρ → (∀ k t, HasDerivAt (g k) (g (k + 1) t) t) → (∀ k t, ‖g k t‖ ≤ C * ρ ^ k * (k.factorial : ℝ)) → (∀ k, g k 0 = 0) → ∀ k t, g k t = 0 := by sorry
