-- Prove2me | Theorems.hex_81.hex_fd.Thm_UpperTheory_padicAlgCl_isIntegral_iff_norm_le_one
-- name    : UpperTheory.padicAlgCl_isIntegral_iff_norm_le_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:32:06.443955+00:00
-- url     : https://prove2.me/theorems/81fdb1e9-6c40-48c0-bf31-9ce355c05f8d
-- title:
--   Upper Theory: padic Alg Cl is Integral iff norm le one
-- statement:
--   The Upper Theory construction uses the padic Alg Cl is Integral iff norm le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IsIntegralIffNormLeOne.lean#L5-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IsIntegralIffNormLeOne.lean#L5-L24

import Mathlib
import Definitions.hex_3a.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsIntegralIffNormLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial

theorem UpperTheory.padicAlgCl_isIntegral_iff_norm_le_one :
    ∀ {l : ℕ} [Fact (Nat.Prime l)] (x : PadicAlgCl l), IsIntegral ℤ_[l] x ↔ ‖x‖ ≤ (1 : ℝ) := by sorry
