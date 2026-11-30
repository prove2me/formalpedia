-- Prove2me | Theorems.hex_83.hex_9d.Thm_ReciprocityTheory_AnForm_P_llT_psh_chart
-- name    : ReciprocityTheory.AnForm.P.llT_psh_chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:58:12.577127+00:00
-- url     : https://prove2.me/theorems/839d4ac3-e645-5978-9717-f60e2e105826
-- title:
--   P: ll T psh chart
-- statement:
--   The P construction uses the ll T psh chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L143-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L143-L198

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

theorem ReciprocityTheory.AnForm.P.llT_psh_chart (t : ℝ) (ht : 0 < t) (ht0 : t ≤ T0) (x : OnePoint ℂ) (j : Fin 2)
    (y : Fin 1 → ℂ) (hy : y ∈ (p1.chart j).target ∩ (p1.chart j).symm ⁻¹' fsPot.U x)
    (v : Fin 1 → ℂ) :
    0 ≤ levi (fun w => fsPot.φ x ((p1.chart j).symm w) + llT t ((p1.chart j).symm w) +
      epsT 2 t * fsPot.φ x ((p1.chart j).symm w)) y v := by sorry
