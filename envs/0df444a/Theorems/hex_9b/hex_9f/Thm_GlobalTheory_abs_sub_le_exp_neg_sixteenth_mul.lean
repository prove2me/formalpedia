-- Prove2me | Theorems.hex_9b.hex_9f.Thm_GlobalTheory_abs_sub_le_exp_neg_sixteenth_mul
-- name    : GlobalTheory.abs_sub_le_exp_neg_sixteenth_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:09:09.376454+00:00
-- url     : https://prove2.me/theorems/9b9fd650-ff67-4d51-b010-4d2e6e19968a
-- title:
--   Global Theory: abs sub le exp neg sixteenth mul
-- statement:
--   The Global Theory construction uses the abs sub le exp neg sixteenth mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AbsSubLeExpNegSixteenthMul.lean#L7-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AbsSubLeExpNegSixteenthMul.lean#L7-L43

import Mathlib
import Definitions.hex_3a.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsSubLeExpNegSixteenthMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Real
open GlobalTheory

theorem GlobalTheory.abs_sub_le_exp_neg_sixteenth_mul :
    ∀ (D Ds n f : ℝ), 0 ≤ D → 0 ≤ Ds → Real.exp 15 ≤ n → 1 ≤ f → |D - Ds| ≤ (2 * Real.exp (-(1 / 4) * n * f * Real.log n) + Real.exp (-n ^ 2 * f)) * Ds + Real.exp (-n ^ 2 * f) * D → |D - Ds| ≤ Real.exp (-(1 / 16) * n * f * Real.log n) * Ds := by sorry
