-- Prove2me | Theorems.hex_b0.hex_7c.Thm_UpperTheory_Reformulated_B_Qi43_pb_mem
-- name    : UpperTheory.Reformulated.B.Qi43.pb_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:45.200801+00:00
-- url     : https://prove2.me/theorems/b07c3631-9748-54f2-8d44-70b34c0d1320
-- title:
--   Qi43: pb mem
-- statement:
--   The Qi43 construction uses the pb mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/PbMem.lean#L5-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/PbMem.lean#L5-L30

import Mathlib
import Definitions.hex_91.hex_ba.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PbMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Reformulated UpperTheory.Reformulated.B UpperTheory.Reformulated.B.Qi43

theorem UpperTheory.Reformulated.B.Qi43.pb_mem {B C : Type} [Group B] [Group C] (J : B →* C) (UQ : Subgroup C)
    (hc : ∀ u ∈ UQ, ∀ g : B, Commute u (J g)) (K : Subgroup B) (x : C) :
    x ∈ UQ ⊔ Subgroup.map J K ↔ ∃ u ∈ UQ, ∃ k ∈ K, x = u * J k := by sorry
