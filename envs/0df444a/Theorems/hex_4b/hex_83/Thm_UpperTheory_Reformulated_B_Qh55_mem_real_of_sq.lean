-- Prove2me | Theorems.hex_4b.hex_83.Thm_UpperTheory_Reformulated_B_Qh55_mem_real_of_sq
-- name    : UpperTheory.Reformulated.B.Qh55.mem_real_of_sq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:25:46.922746+00:00
-- url     : https://prove2.me/theorems/4b83a808-23b7-44eb-bb9e-42fb0e842853
-- title:
--   Qh55: mem real of sq
-- statement:
--   The Qh55 construction uses the mem real of sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MemRealOfSq.lean#L3-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MemRealOfSq.lean#L3-L14

import Mathlib
import Definitions.hex_01.hex_a9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemRealOfSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qh55.mem_real_of_sq :
    ∀ {Y : Type} [inst : Field Y] {δ : Y}
    {q : ℕ}, (0 : ℕ) < q → δ ^ (2 : ℕ) = (↑q : Y) → δ ∈ NumberField.maximalRealSubfield Y := by sorry
