-- Prove2me | Theorems.hex_5d.hex_3d.Thm_ReciprocityTheory_AnForm_P_llT_smooth
-- name    : ReciprocityTheory.AnForm.P.llT_smooth
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:55:37.998416+00:00
-- url     : https://prove2.me/theorems/5d3d8eca-576a-43fd-85e8-4f59d6835d19
-- title:
--   P: ll T smooth
-- statement:
--   The P construction uses the ll T smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L140-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L140-L141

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

theorem ReciprocityTheory.AnForm.P.llT_smooth (t : ℝ) (ht : 0 < t) (ht0 : t ≤ T0) : p1.Smooth (llT t) := by sorry
