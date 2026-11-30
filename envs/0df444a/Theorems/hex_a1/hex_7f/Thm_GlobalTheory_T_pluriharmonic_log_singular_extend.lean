-- Prove2me | Theorems.hex_a1.hex_7f.Thm_GlobalTheory_T_pluriharmonic_log_singular_extend
-- name    : GlobalTheory.T.pluriharmonic_log_singular_extend
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:56:01.333439+00:00
-- url     : https://prove2.me/theorems/a17f3125-df72-5f45-9215-1ad2c504b171
-- title:
--   T: pluriharmonic log singular extend
-- statement:
--   The T construction uses the pluriharmonic log singular extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PluriharmonicLogSingularExtendStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PluriharmonicLogSingularExtendStatement.lean#L9-L10

import Mathlib
import Definitions.hex_aa.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicLogSingularExtend
import Mathlib
import Definitions.hex_9b.hex_1b.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshPoisson
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_e6.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicLogSingularExtendStatement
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

theorem GlobalTheory.T.pluriharmonic_log_singular_extend : ∀ (e : ℕ) (S : Finset (Fin e)) (c : Fin e → ℂ) (R : ℝ) (f : (Fin e → ℂ) → ℝ), 0 < R → R ≤ 1 → (∀ i ∈ S, c i = 0) → ContDiffOn ℝ ∞ f {z | z ∈ Metric.ball c R ∧ ∀ i ∈ S, z i ≠ 0} → (∀ z ∈ Metric.ball c R, (∀ i ∈ S, z i ≠ 0) → ∀ w, levi f z w = 0) → (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ z ∈ Metric.ball c R, (∀ i ∈ S, z i ≠ 0) → |f z| ≤ K - ε * ∑ i ∈ S, Real.log ‖z i‖) → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧ ∃ g : (Fin e → ℂ) → ℝ, ContDiffOn ℝ ∞ g (Metric.ball c ρ) ∧ ∀ z ∈ Metric.ball c ρ, (∀ i ∈ S, z i ≠ 0) → g z = f z := by sorry
