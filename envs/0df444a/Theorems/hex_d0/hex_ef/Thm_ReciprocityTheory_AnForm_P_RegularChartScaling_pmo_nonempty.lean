-- Prove2me | Theorems.hex_d0.hex_ef.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_pmo_nonempty
-- name    : ReciprocityTheory.AnForm.P.RegularChartScaling.pmo_nonempty
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:23:00.318552+00:00
-- url     : https://prove2.me/theorems/d0ef1677-7480-444f-b579-787d78c77d6e
-- title:
--   Regular Chart Scaling: pmo nonempty
-- statement:
--   The Regular Chart Scaling construction uses the pmo nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/RegChartB.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/RegChartB.lean#L59-L62

import Definitions.hex_3e.hex_6c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartA
import Definitions.hex_2c.hex_94.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.RegularChartScaling
open MeasureTheory Metric Filter Topology Set
open ReciprocityTheory.AnForm.A
noncomputable section
variable {D : ℕ}
variable {S : Finset (Fin D)} {u : (Fin D → ℂ) → ℝ} {R C₅ : ℝ}

theorem ReciprocityTheory.AnForm.P.RegularChartScaling.pmo_nonempty (z : Fin D → ℂ) {s : ℝ} (hs : 0 < s) :
    (u '' (closedBall z s \ coordDiv S)).Nonempty := by sorry
