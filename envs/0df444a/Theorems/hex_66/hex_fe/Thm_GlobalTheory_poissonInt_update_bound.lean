-- Prove2me | Theorems.hex_66.hex_fe.Thm_GlobalTheory_poissonInt_update_bound
-- name    : GlobalTheory.poissonInt_update_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:34:22.061361+00:00
-- url     : https://prove2.me/theorems/66fe40f6-8e93-4001-a284-a4c95415fa82
-- title:
--   Global Theory: poisson Int update bound
-- statement:
--   The Global Theory construction uses the poisson Int update bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogBoundDescendsToSmallerSet.lean#L9-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogBoundDescendsToSmallerSet.lean#L9-L88

import Mathlib
import Definitions.hex_9b.hex_1b.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshPoisson
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_db.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBoundDescendsToSmallerSet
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

theorem GlobalTheory.poissonInt_update_bound (e : ℕ) (S : Finset (Fin e)) (i : Fin e) (c : Fin e → ℂ) (R r : ℝ)
    (f : (Fin e → ℂ) → ℝ) (hr : 0 < r) (hrR : r < R) (hci : c i = 0) (hiS : i ∉ S)
    (hf : ContinuousOn f {z | z ∈ Metric.ball c R ∧ ∀ k ∈ insert i S, z k ≠ 0})
    (hb : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ z ∈ Metric.ball c R, (∀ k ∈ insert i S, z k ≠ 0) →
      |f z| ≤ K - ε * ∑ k ∈ insert i S, Real.log ‖z k‖) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ z ∈ Metric.ball c r, (∀ k ∈ S, z k ≠ 0) →
      |ReciprocityTheory.AnForm.A.poissonInt (fun ζ => f (Function.update z i ζ)) r (z i)| ≤
        K - ε * ∑ k ∈ S, Real.log ‖z k‖ := by sorry
