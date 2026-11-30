-- Prove2me | Theorems.hex_d8.hex_e9.Thm_GlobalTheory_norm_multiset_prod_le_pow_card_of_forall_le
-- name    : GlobalTheory.norm_multiset_prod_le_pow_card_of_forall_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:41:46.132223+00:00
-- url     : https://prove2.me/theorems/d8e9e64a-7019-4309-9163-0ab33c391b71
-- title:
--   Global Theory: norm multiset prod le pow card of forall le
-- statement:
--   The Global Theory construction uses the norm multiset prod le pow card of forall le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormMultisetSumLeOfForallLeUltrametric.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormMultisetSumLeOfForallLeUltrametric.lean#L18-L27

import Mathlib
import Definitions.hex_b8.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormMultisetSumLeOfForallLeUltrametric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Polynomial

theorem GlobalTheory.norm_multiset_prod_le_pow_card_of_forall_le {K : Type} [NormedField K]
    (m : Multiset K) {B : ℝ} (h : ∀ x ∈ m, ‖x‖ ≤ B) :
    ‖m.prod‖ ≤ B ^ Multiset.card m := by sorry
