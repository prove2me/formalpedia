-- Prove2me | Theorems.hex_49.hex_d6.Thm_LevelTowerAlt_Sg_submean_of_small
-- name    : LevelTowerAlt.Sg.submean_of_small
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:20:08.64117+00:00
-- url     : https://prove2.me/theorems/49d675f3-bbe4-4ad7-b62e-35cc6e994f76
-- title:
--   Sg: submean of small
-- statement:
--   The Sg construction uses the submean of small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/IsPshOfTangent.lean#L13-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/IsPshOfTangent.lean#L13-L56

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

theorem LevelTowerAlt.Sg.submean_of_small {g : ℂ → ℝ} (hc : ContinuousOn g (closedBall 0 1))
    (h : ∀ a ∈ ball (0 : ℂ) 1, ∃ s0 > 0, ∀ s, 0 < s → s < s0 → g a ≤ circleAverage g a s) :
    g 0 ≤ circleAverage g 0 1 := by sorry
