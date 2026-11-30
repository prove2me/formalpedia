-- Prove2me | Theorems.hex_bf.hex_5d.Thm_UpperTheory_Reformulated_B_Ydc3_main
-- name    : UpperTheory.Reformulated.B.Ydc3.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:02.390249+00:00
-- url     : https://prove2.me/theorems/bf5dc490-cef8-4a26-9986-1574460385ab
-- title:
--   Ydc3: main
-- statement:
--   The Ydc3 construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsExtraSide.lean#L3-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsExtraSide.lean#L3-L24

import Mathlib
import Definitions.hex_3d.hex_43.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraSide
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Ydc3.main :
    ∀ {d : ℕ}, (0 : ℕ) < d → ∀ {z : ℂ}, z ^ (2 : ℕ) = -(↑d : ℂ) → (starRingEnd ℂ : ℂ → ℂ) z = -z := by sorry
