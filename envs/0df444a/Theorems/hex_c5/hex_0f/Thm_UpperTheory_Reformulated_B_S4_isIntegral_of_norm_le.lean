-- Prove2me | Theorems.hex_c5.hex_0f.Thm_UpperTheory_Reformulated_B_S4_isIntegral_of_norm_le
-- name    : UpperTheory.Reformulated.B.S4.isIntegral_of_norm_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:57:29.326197+00:00
-- url     : https://prove2.me/theorems/c50f4466-042d-46da-b755-2e1088b92090
-- title:
--   S4: is Integral of norm le
-- statement:
--   The S4 construction uses the is Integral of norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IsIntegralOfNormLe.lean#L5-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IsIntegralOfNormLe.lean#L5-L20

import Mathlib
import Definitions.hex_86.hex_97.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsIntegralOfNormLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Reformulated UpperTheory.Reformulated.B UpperTheory.Reformulated.B.S4

theorem UpperTheory.Reformulated.B.S4.isIntegral_of_norm_le {l : ℕ} [Fact l.Prime] {z : PadicAlgCl l} (hz : ‖z‖ ≤ 1) : IsIntegral ℤ_[l] z := by sorry
