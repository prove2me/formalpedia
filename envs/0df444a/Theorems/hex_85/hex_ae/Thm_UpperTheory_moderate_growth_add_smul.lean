-- Prove2me | Theorems.hex_85.hex_ae.Thm_UpperTheory_moderate_growth_add_smul
-- name    : UpperTheory.moderate_growth_add_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:32:01.853029+00:00
-- url     : https://prove2.me/theorems/85ae886e-7583-54ce-9cd3-6cb5688d8260
-- title:
--   Upper Theory: moderate growth add smul
-- statement:
--   The Upper Theory construction uses the moderate growth add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ModerateGrowthAddSmul.lean#L3-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ModerateGrowthAddSmul.lean#L3-L20

import Mathlib
import Definitions.hex_63.hex_f6.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ModerateGrowthAddSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.moderate_growth_add_smul :
    ∀ {Y : Type} (h : Y → ℝ) (f g : Y → ℂ) (z : ℂ), (∀ y, 1 ≤ h y) →
        (∃ (C : ℝ) (N : ℕ), ∀ y, ‖f y‖ ≤ C * h y ^ N) → (∃ (C : ℝ) (N : ℕ), ∀ y, ‖g y‖ ≤ C * h y ^ N) →
        ∃ (C : ℝ) (N : ℕ), ∀ y, ‖f y + z * g y‖ ≤ C * h y ^ N := by sorry
