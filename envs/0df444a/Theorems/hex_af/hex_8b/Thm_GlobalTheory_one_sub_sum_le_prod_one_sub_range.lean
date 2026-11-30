-- Prove2me | Theorems.hex_af.hex_8b.Thm_GlobalTheory_one_sub_sum_le_prod_one_sub_range
-- name    : GlobalTheory.one_sub_sum_le_prod_one_sub_range
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:08:09.644906+00:00
-- url     : https://prove2.me/theorems/af8b27ee-4df0-565f-bd2f-cab91c4b4f83
-- title:
--   Global Theory: one sub sum le prod one sub range
-- statement:
--   The Global Theory construction uses the one sub sum le prod one sub range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OneSubSumLeProdOneSubRange.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OneSubSumLeProdOneSubRange.lean#L8-L17

import Mathlib
import Definitions.hex_20.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneSubSumLeProdOneSubRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory

theorem GlobalTheory.one_sub_sum_le_prod_one_sub_range (x : ℕ → ℝ) (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1)
    (r : ℕ) : 1 - ∑ i ∈ Finset.range r, x i ≤ ∏ i ∈ Finset.range r, (1 - x i) := by sorry
