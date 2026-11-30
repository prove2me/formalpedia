-- Prove2me | Theorems.hex_ad.hex_90.Thm_UpperTheory_Reformulated_B_Qk66_aeval_comm
-- name    : UpperTheory.Reformulated.B.Qk66.aeval_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:16:50.501831+00:00
-- url     : https://prove2.me/theorems/ad905abc-8918-41e8-8f31-bd132a6e7803
-- title:
--   Qk66: aeval comm
-- statement:
--   The Qk66 construction uses the aeval comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AevalComm.lean#L3-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AevalComm.lean#L3-L22

import Mathlib
import Definitions.hex_28.hex_32.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AevalComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qk66.aeval_comm :
    ∀ {L M N : Type} [inst : Field L]
    [inst_1 : AddCommGroup M] [inst_2 : _root_.Module L M] [inst_3 : AddCommGroup N] [inst_4 : _root_.Module L N]
    (φ : M →ₗ[L] N) (A : Module.End L M) (A' : Module.End L N),
    (∀ (y : M), (φ : M → N) ((A : M → M) y) = (A' : N → N) ((φ : M → N) y)) →
      ∀ (Q : Polynomial L) (y : M),
        (φ : M → N) (((Polynomial.aeval A : Polynomial L → Module.End L M) Q : M → M) y) =
          ((Polynomial.aeval A' : Polynomial L → Module.End L N) Q : N → N) ((φ : M → N) y) := by sorry
