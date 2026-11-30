-- Prove2me | Theorems.hex_58.hex_b7.Thm_GlobalTheory_T_pluriharmonic_log_growth_extension
-- name    : GlobalTheory.T.pluriharmonic_log_growth_extension
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:30:29.61666+00:00
-- url     : https://prove2.me/theorems/58b7ea17-a7ce-4914-94f9-4f5c63200094
-- title:
--   T: pluriharmonic log growth extension
-- statement:
--   The T construction uses the pluriharmonic log growth extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PluriharmonicLogGrowthExtensionStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PluriharmonicLogGrowthExtensionStatement.lean#L9-L10

import Mathlib
import Definitions.hex_01.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicLogGrowthExtension
import Mathlib
import Definitions.hex_9b.hex_1b.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshPoisson
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_47.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicLogGrowthExtensionStatement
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

theorem GlobalTheory.T.pluriharmonic_log_growth_extension : ∀ (e : ℕ) (S : Finset (Fin e)) (i : Fin e) (c : Fin e → ℂ) (R r : ℝ) (f : (Fin e → ℂ) → ℝ), 0 < r → r < R → R ≤ 1 → c i = 0 → i ∉ S → ContDiffOn ℝ ∞ f {z | z ∈ Metric.ball c R ∧ ∀ k ∈ insert i S, z k ≠ 0} → (∀ z ∈ Metric.ball c R, (∀ k ∈ insert i S, z k ≠ 0) → ∀ w, levi f z w = 0) → (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ z ∈ Metric.ball c R, (∀ k ∈ insert i S, z k ≠ 0) → |f z| ≤ K - ε * ∑ k ∈ insert i S, Real.log ‖z k‖) → ∀ z ∈ Metric.ball c r, (∀ k ∈ S, z k ≠ 0) → z i ≠ 0 → ReciprocityTheory.AnForm.A.poissonInt (fun ζ => f (Function.update z i ζ)) r (z i) = f z := by sorry
