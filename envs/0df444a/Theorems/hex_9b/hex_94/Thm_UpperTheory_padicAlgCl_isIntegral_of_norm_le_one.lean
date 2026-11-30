-- Prove2me | Theorems.hex_9b.hex_94.Thm_UpperTheory_padicAlgCl_isIntegral_of_norm_le_one
-- name    : UpperTheory.padicAlgCl_isIntegral_of_norm_le_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:32:07.376307+00:00
-- url     : https://prove2.me/theorems/9b94c701-8c25-50ff-8a75-e0b4d34f8387
-- title:
--   Upper Theory: padic Alg Cl is Integral of norm le one
-- statement:
--   The Upper Theory construction uses the padic Alg Cl is Integral of norm le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IsIntegralOfNormLeOne.lean#L3-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IsIntegralOfNormLeOne.lean#L3-L17

import Mathlib
import Definitions.hex_22.hex_6b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsIntegralOfNormLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.padicAlgCl_isIntegral_of_norm_le_one :
    ∀ {l : ℕ} [Fact l.Prime] (x : PadicAlgCl l), ‖x‖ ≤ 1 → IsIntegral ℤ_[l] x := by sorry
