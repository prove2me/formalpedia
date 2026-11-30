-- Prove2me | Theorems.hex_49.hex_52.Thm_UpperTheory_Reformulated_B_NormLeOneOfIsIntegral_norm_le_one_of_isIntegral
-- name    : UpperTheory.Reformulated.B.NormLeOneOfIsIntegral.norm_le_one_of_isIntegral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:14:45.758804+00:00
-- url     : https://prove2.me/theorems/495210d0-33fb-4f43-8b75-a7bdfe3375d1
-- title:
--   Norm Le One Of Is Integral: norm le one of is Integral
-- statement:
--   The Norm Le One Of Is Integral construction uses the norm le one of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/NormLeOneOfIsIntegral.lean#L5-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/NormLeOneOfIsIntegral.lean#L5-L17

import Mathlib
import Definitions.hex_eb.hex_2e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Reformulated UpperTheory.Reformulated.B UpperTheory.Reformulated.B.NormLeOneOfIsIntegral

theorem UpperTheory.Reformulated.B.NormLeOneOfIsIntegral.norm_le_one_of_isIntegral (l : ℕ) [Fact l.Prime] (x : PadicAlgCl l) (hx : IsIntegral ℤ_[l] x) : ‖x‖ ≤ 1 := by sorry
