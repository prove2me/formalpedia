-- Prove2me | Theorems.hex_c6.hex_be.Thm_UpperTheory_Reformulated_B_Qh67_imag_of_sq
-- name    : UpperTheory.Reformulated.B.Qh67.imag_of_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:53.774896+00:00
-- url     : https://prove2.me/theorems/c6bec681-b182-4f0c-b98c-720bd502348c
-- title:
--   Qh67: imag of sq
-- statement:
--   The Qh67 construction uses the imag of sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImagOfSq.lean#L3-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImagOfSq.lean#L3-L26

import Mathlib
import Definitions.hex_b3.hex_cb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImagOfSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qh67.imag_of_sq :
    ∀ {c : ℂ} {d : ℕ},
    (0 : ℕ) < d → c ^ (2 : ℕ) = -(↑d : ℂ) → (starRingEnd ℂ : ℂ → ℂ) c = -c ∧ c ≠ (0 : ℂ) := by sorry
