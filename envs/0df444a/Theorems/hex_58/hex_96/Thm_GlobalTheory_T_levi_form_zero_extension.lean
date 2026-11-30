-- Prove2me | Theorems.hex_58.hex_96.Thm_GlobalTheory_T_levi_form_zero_extension
-- name    : GlobalTheory.T.levi_form_zero_extension
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:29:16.8528+00:00
-- url     : https://prove2.me/theorems/58961771-ff22-4559-bbe6-29603c7bb4d9
-- title:
--   T: levi form zero extension
-- statement:
--   The T construction uses the levi form zero extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviFormZeroExtensionStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviFormZeroExtensionStatement.lean#L9-L10

import Mathlib
import Definitions.hex_89.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormZeroExtension
import Mathlib
import Definitions.hex_9b.hex_1b.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshPoisson
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_5c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormZeroExtensionStatement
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

theorem GlobalTheory.T.levi_form_zero_extension : ∀ (e : ℕ) (S : Finset (Fin e)) (i : Fin e) (c : Fin e → ℂ) (r : ℝ) (f g : (Fin e → ℂ) → ℝ), ContDiffOn ℝ ∞ g {z | z ∈ Metric.ball c r ∧ ∀ k ∈ S, z k ≠ 0} → (∀ z ∈ Metric.ball c r, (∀ k ∈ S, z k ≠ 0) → z i ≠ 0 → g z = f z) → (∀ z ∈ Metric.ball c r, (∀ k ∈ S, z k ≠ 0) → z i ≠ 0 → ∀ w, levi f z w = 0) → ∀ z ∈ Metric.ball c r, (∀ k ∈ S, z k ≠ 0) → ∀ w, levi g z w = 0 := by sorry
