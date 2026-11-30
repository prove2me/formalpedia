-- Prove2me | Theorems.hex_cc.hex_a2.Thm_ReciprocityTheory_AnForm_P_llT_smooth_chart
-- name    : ReciprocityTheory.AnForm.P.llT_smooth_chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:19:24.892296+00:00
-- url     : https://prove2.me/theorems/cca221e3-753a-4480-bb18-48642dad88f1
-- title:
--   P: ll T smooth chart
-- statement:
--   The P construction uses the ll T smooth chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L120-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L120-L138

import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
import Definitions.hex_17.hex_85.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section

theorem ReciprocityTheory.AnForm.P.llT_smooth_chart (t : ℝ) (ht : 0 < t) (ht0 : t ≤ T0) (j : Fin 2) :
    ContDiffOn ℝ ∞ (llT t ∘ (p1.chart j).symm) ((p1.chart j).target ∩ (p1.chart j).symm ⁻¹' Set.univ) := by sorry
