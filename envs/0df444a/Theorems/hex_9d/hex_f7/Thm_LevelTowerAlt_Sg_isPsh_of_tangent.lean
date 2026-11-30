-- Prove2me | Theorems.hex_9d.hex_f7.Thm_LevelTowerAlt_Sg_isPsh_of_tangent
-- name    : LevelTowerAlt.Sg.isPsh_of_tangent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:20:06.59006+00:00
-- url     : https://prove2.me/theorems/9df7bfbd-f3a5-459d-8d0c-628e80e020ef
-- title:
--   Sg: is Psh of tangent
-- statement:
--   The Sg construction uses the is Psh of tangent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/IsPshOfTangent.lean#L58-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/IsPshOfTangent.lean#L58-L95

import Mathlib
import Definitions.hex_f7.hex_db.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtB
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_a1.hex_fc.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DeterminantCauchySchwarz
import Definitions.hex_7f.hex_8e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_IsPshOfTangent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Metric Real Filter Topology Matrix ReciprocityTheory.AnForm.A ReciprocityTheory.AnForm.A.PlurisubharmonicExtension
open scoped ComplexOrder
noncomputable section
open LevelTowerAlt LevelTowerAlt.Sg

theorem LevelTowerAlt.Sg.isPsh_of_tangent {n : ℕ} {U : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → ℝ} (hc : ContinuousOn f U)
    (h : ∀ t0 ∈ U, ∃ (V : Set (Fin n → ℂ)) (F : (Fin n → ℂ) → ℂ) (c : ℝ), IsOpen V ∧ t0 ∈ V ∧
      DifferentiableOn ℂ F V ∧ (∀ t ∈ V, F t ≠ 0) ∧ (∀ t ∈ V, 2 * log ‖F t‖ + c ≤ f t) ∧
      f t0 ≤ 2 * log ‖F t0‖ + c) : IsPsh U f := by sorry
