-- Prove2me | Theorems.hex_9c.hex_8e.Thm_UpperTheory_Reformulated_B_ExistsInjectiveCharacter_exists_injective_char
-- name    : UpperTheory.Reformulated.B.ExistsInjectiveCharacter.exists_injective_char
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:22.000542+00:00
-- url     : https://prove2.me/theorems/9c8ed907-ad42-4b1c-a410-60b1b85dc6ac
-- title:
--   Exists Injective Character: exists injective char
-- statement:
--   The Exists Injective Character construction uses the exists injective char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsInjectiveCharacter.lean#L3-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsInjectiveCharacter.lean#L3-L12

import Mathlib
import Definitions.hex_95.hex_0d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsInjectiveCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.ExistsInjectiveCharacter.exists_injective_char :
    ∀ (p : ℕ) [inst : Fact (Nat.Prime p)],
    ∃ (lam0 : (ZMod p)ˣ →* ℂˣ), Function.Injective (⇑lam0 : (ZMod p)ˣ → ℂˣ) := by sorry
