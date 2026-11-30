-- Prove2me | Theorems.hex_ba.hex_85.Thm_GlobalTheory_levi_eq_zero_of_eq_off_coord_hyperplane
-- name    : GlobalTheory.levi_eq_zero_of_eq_off_coord_hyperplane
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:33:07.252551+00:00
-- url     : https://prove2.me/theorems/ba85e873-8fb8-5000-871c-1cd8682e2081
-- title:
--   Global Theory: levi eq zero of eq off coord hyperplane
-- statement:
--   The Global Theory construction uses the levi eq zero of eq off coord hyperplane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviFormZeroExtension.lean#L9-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviFormZeroExtension.lean#L9-L61

import Mathlib
import Definitions.hex_9b.hex_1b.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshPoisson
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_89.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormZeroExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory ReciprocityTheory.AnForm
open scoped ContDiff
open GlobalTheory

theorem GlobalTheory.levi_eq_zero_of_eq_off_coord_hyperplane :
    ∀ (e : ℕ) (S : Finset (Fin e)) (i : Fin e) (c : Fin e → ℂ) (r : ℝ) (f g : (Fin e → ℂ) → ℝ), ContDiffOn ℝ ∞ g {z | z ∈ Metric.ball c r ∧ ∀ k ∈ S, z k ≠ 0} → (∀ z ∈ Metric.ball c r, (∀ k ∈ S, z k ≠ 0) → z i ≠ 0 → g z = f z) → (∀ z ∈ Metric.ball c r, (∀ k ∈ S, z k ≠ 0) → z i ≠ 0 → ∀ w, levi f z w = 0) → ∀ z ∈ Metric.ball c r, (∀ k ∈ S, z k ≠ 0) → ∀ w, levi g z w = 0 := by sorry
