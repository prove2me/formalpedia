-- Prove2me | Theorems.hex_67.hex_d0.Thm_UpperTheory_Reformulated_B_Qk60_conj_eq_neg_of_sq
-- name    : UpperTheory.Reformulated.B.Qk60.conj_eq_neg_of_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:25:57.163175+00:00
-- url     : https://prove2.me/theorems/67d06556-1761-4947-94a2-121a8daed645
-- title:
--   Qk60: conj eq neg of sq
-- statement:
--   The Qk60 construction uses the conj eq neg of sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ConjEqNegOfSq.lean#L3-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ConjEqNegOfSq.lean#L3-L20

import Mathlib
import Definitions.hex_22.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjEqNegOfSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qk60.conj_eq_neg_of_sq :
    ∀ {z : ℂ} {d : ℕ},
    (0 : ℕ) < d → z ^ (2 : ℕ) = -(↑d : ℂ) → (starRingEnd ℂ : ℂ → ℂ) z = -z := by sorry
