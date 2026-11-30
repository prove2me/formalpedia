-- Prove2me | Theorems.hex_9d.hex_58.Thm_GlobalTheory_exp_neg_two_mul_le_one_sub
-- name    : GlobalTheory.exp_neg_two_mul_le_one_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:02:38.701289+00:00
-- url     : https://prove2.me/theorems/9d58a230-f2f5-544b-aced-090d1f685db3
-- title:
--   Global Theory: exp neg two mul le one sub
-- statement:
--   The Global Theory construction uses the exp neg two mul le one sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ProdOneSubBoundedBelowOfSummable.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ProdOneSubBoundedBelowOfSummable.lean#L8-L17

import Mathlib
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdOneSubBoundedBelowOfSummable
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

theorem GlobalTheory.exp_neg_two_mul_le_one_sub {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2) :
    Real.exp (-(2 * s)) ≤ 1 - s := by sorry
