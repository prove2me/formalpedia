-- Prove2me | Theorems.hex_c4.hex_32.Thm_ReciprocityTheory_AnForm_P_llT_psh
-- name    : ReciprocityTheory.AnForm.P.llT_psh
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:58:28.832186+00:00
-- url     : https://prove2.me/theorems/c4322b02-751f-4a8c-bd84-30025b905948
-- title:
--   P: ll T psh
-- statement:
--   The P construction uses the ll T psh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L200-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L200-L203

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

theorem ReciprocityTheory.AnForm.P.llT_psh (t : ℝ) (ht : 0 < t) (ht0 : t ≤ T0) :
    IsPsh p1 (fsPot + LocPot.ofFun (llT t) + fsPot.rsmul (epsT 2 t)) := by sorry
