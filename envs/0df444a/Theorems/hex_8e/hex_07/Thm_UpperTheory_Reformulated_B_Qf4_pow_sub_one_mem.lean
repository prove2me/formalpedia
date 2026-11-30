-- Prove2me | Theorems.hex_8e.hex_07.Thm_UpperTheory_Reformulated_B_Qf4_pow_sub_one_mem
-- name    : UpperTheory.Reformulated.B.Qf4.pow_sub_one_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:25:43.219606+00:00
-- url     : https://prove2.me/theorems/8e07073b-7e50-46c6-bce0-57c7a0efcdff
-- title:
--   Qf4: pow sub one mem
-- statement:
--   The Qf4 construction uses the pow sub one mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/PowSubOneMem.lean#L3-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/PowSubOneMem.lean#L3-L19

import Mathlib
import Definitions.hex_f5.hex_cb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PowSubOneMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qf4.pow_sub_one_mem :
    ∀ {S : Type} [inst : CommRing S] (J : Ideal S) (p : ℕ),
    Nat.Prime p → (↑p : S) ∈ J → ∀ (x : S), x - (1 : S) ∈ J → ∀ (j : ℕ), x ^ p ^ j - (1 : S) ∈ J ^ (j + (1 : ℕ)) := by sorry
