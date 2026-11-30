-- Prove2me | Theorems.hex_91.hex_03.Thm_UpperTheory_Reformulated_B_ConjEqNegOfSquare_conj_eq_neg_of_sq
-- name    : UpperTheory.Reformulated.B.ConjEqNegOfSquare.conj_eq_neg_of_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:25:30.055632+00:00
-- url     : https://prove2.me/theorems/9103290b-7d71-438a-8c5b-2596ed2ac6bd
-- title:
--   Conj Eq Neg Of Square: conj eq neg of sq
-- statement:
--   The Conj Eq Neg Of Square construction uses the conj eq neg of sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ConjEqNegOfSquare.lean#L3-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ConjEqNegOfSquare.lean#L3-L23

import Mathlib
import Definitions.hex_0f.hex_ee.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjEqNegOfSquare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.ConjEqNegOfSquare.conj_eq_neg_of_sq :
    ∀ {d : ℕ},
    (0 : ℕ) < d → ∀ {z : ℂ}, z ^ (2 : ℕ) = -(↑d : ℂ) → (starRingEnd ℂ : ℂ → ℂ) z = -z := by sorry
