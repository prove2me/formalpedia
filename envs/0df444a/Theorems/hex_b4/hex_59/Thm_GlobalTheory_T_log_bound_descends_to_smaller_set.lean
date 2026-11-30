-- Prove2me | Theorems.hex_b4.hex_59.Thm_GlobalTheory_T_log_bound_descends_to_smaller_set
-- name    : GlobalTheory.T.log_bound_descends_to_smaller_set
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:29:32.683847+00:00
-- url     : https://prove2.me/theorems/b45987cd-9244-4962-800a-78fe29d4c84e
-- title:
--   T: log bound descends to smaller set
-- statement:
--   The T construction uses the log bound descends to smaller set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogBoundDescendsToSmallerSetStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogBoundDescendsToSmallerSetStatement.lean#L9-L10

import Mathlib
import Definitions.hex_db.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBoundDescendsToSmallerSet
import Mathlib
import Definitions.hex_9b.hex_1b.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshPoisson
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_64.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBoundDescendsToSmallerSetStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.log_bound_descends_to_smaller_set : ∀ (e : ℕ) (S : Finset (Fin e)) (i : Fin e) (c : Fin e → ℂ) (R r : ℝ) (f : (Fin e → ℂ) → ℝ), 0 < r → r < R → c i = 0 → i ∉ S → ContinuousOn f {z | z ∈ Metric.ball c R ∧ ∀ k ∈ insert i S, z k ≠ 0} → (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ z ∈ Metric.ball c R, (∀ k ∈ insert i S, z k ≠ 0) → |f z| ≤ K - ε * ∑ k ∈ insert i S, Real.log ‖z k‖) → ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ z ∈ Metric.ball c r, (∀ k ∈ S, z k ≠ 0) → |ReciprocityTheory.AnForm.A.poissonInt (fun ζ => f (Function.update z i ζ)) r (z i)| ≤ K - ε * ∑ k ∈ S, Real.log ‖z k‖ := by sorry
