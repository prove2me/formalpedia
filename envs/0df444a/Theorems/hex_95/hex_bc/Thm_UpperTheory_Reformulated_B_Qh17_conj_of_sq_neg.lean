-- Prove2me | Theorems.hex_95.hex_bc.Thm_UpperTheory_Reformulated_B_Qh17_conj_of_sq_neg
-- name    : UpperTheory.Reformulated.B.Qh17.conj_of_sq_neg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:25:43.915949+00:00
-- url     : https://prove2.me/theorems/95bcef31-041a-543d-ba7f-684d66d73bdc
-- title:
--   Qh17: conj of sq neg
-- statement:
--   The Qh17 construction uses the conj of sq neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ConjOfSqNeg.lean#L3-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ConjOfSqNeg.lean#L3-L22

import Mathlib
import Definitions.hex_f4.hex_52.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjOfSqNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qh17.conj_of_sq_neg :
    ∀ {t : ℂ} {r : ℝ},
    r < (0 : ℝ) → t ^ (2 : ℕ) = (↑r : ℂ) → (starRingEnd ℂ : ℂ → ℂ) t = -t := by sorry
