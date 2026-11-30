-- Prove2me | Theorems.hex_ac.hex_ca.Thm_GlobalTheory_norm_multiset_sum_le_of_forall_le_ultrametric
-- name    : GlobalTheory.norm_multiset_sum_le_of_forall_le_ultrametric
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:41:45.618897+00:00
-- url     : https://prove2.me/theorems/acca4c70-6337-483f-80df-2da36a82cf06
-- title:
--   Global Theory: norm multiset sum le of forall le ultrametric
-- statement:
--   The Global Theory construction uses the norm multiset sum le of forall le ultrametric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormMultisetSumLeOfForallLeUltrametric.lean#L7-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormMultisetSumLeOfForallLeUltrametric.lean#L7-L16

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

theorem GlobalTheory.norm_multiset_sum_le_of_forall_le_ultrametric {K : Type} [NormedField K]
    [IsUltrametricDist K] (m : Multiset K) {C : ℝ} (hC : 0 ≤ C) (h : ∀ x ∈ m, ‖x‖ ≤ C) :
    ‖m.sum‖ ≤ C := by sorry
