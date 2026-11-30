-- Prove2me | Theorems.hex_cf.hex_09.Thm_ReciprocityTheory_AnForm_P_rm_le
-- name    : ReciprocityTheory.AnForm.P.rm_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:46:41.205407+00:00
-- url     : https://prove2.me/theorems/cf09e8b0-07ec-4816-97a9-8bb23adc7937
-- title:
--   P: rm le
-- statement:
--   The P construction uses the rm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L28-L31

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
open ReciprocityTheory.AnForm.A

theorem ReciprocityTheory.AnForm.P.rm_le {η a b m : ℝ} (hη : 0 ≤ η) (ha : a ≤ m) (hb : b ≤ m) :
    regMax η ![a, b] ≤ m + η / 2 := by sorry
