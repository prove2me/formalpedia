-- Prove2me | Theorems.hex_7a.hex_65.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_closedBall_sub_of
-- name    : ReciprocityTheory.AnForm.P.RegularChartScaling.closedBall_sub_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:00:37.040633+00:00
-- url     : https://prove2.me/theorems/7a656a0c-9c8f-4877-9c7a-6b6bf4a47301
-- title:
--   Regular Chart Scaling: closed Ball sub of
-- statement:
--   The Regular Chart Scaling construction uses the closed Ball sub of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/RegChartC.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/RegChartC.lean#L12-L18

import Definitions.hex_2c.hex_94.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartB
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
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

theorem ReciprocityTheory.AnForm.P.RegularChartScaling.closedBall_sub_of {z : Fin D → ℂ} {r s R : ℝ} (hz : z ∈ ball (0 : Fin D → ℂ) r)
    (hs : s ≤ R - r) : closedBall z s ⊆ ball 0 R := by sorry
