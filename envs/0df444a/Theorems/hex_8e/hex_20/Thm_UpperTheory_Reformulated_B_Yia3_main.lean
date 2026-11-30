-- Prove2me | Theorems.hex_8e.hex_20.Thm_UpperTheory_Reformulated_B_Yia3_main
-- name    : UpperTheory.Reformulated.B.Yia3.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:00.655431+00:00
-- url     : https://prove2.me/theorems/8e20ca51-03fe-4092-a73d-9044d96919f2
-- title:
--   Yia3: main
-- statement:
--   The Yia3 construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsSideMore.lean#L3-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsSideMore.lean#L3-L15

import Mathlib
import Definitions.hex_70.hex_c8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideMore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Yia3.main :
    ∀ (r : ℝ), (0 : ℝ) < r → ∀ (k : ℕ), (↑(r ^ (2 : ℕ)) : ℂ) ^ ((↑k : ℂ) / (2 : ℂ)) = (↑r : ℂ) ^ k := by sorry
