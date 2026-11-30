-- Prove2me | Theorems.hex_d7.hex_76.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_norm_coord_le_of_ball
-- name    : ReciprocityTheory.AnForm.P.RegularChartScaling.norm_coord_le_of_ball
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:23:54.800841+00:00
-- url     : https://prove2.me/theorems/d7762530-3335-4c4c-8e87-feb3a630cf17
-- title:
--   Regular Chart Scaling: norm coord le of ball
-- statement:
--   The Regular Chart Scaling construction uses the norm coord le of ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/RegChartB.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/RegChartB.lean#L28-L30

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

theorem ReciprocityTheory.AnForm.P.RegularChartScaling.norm_coord_le_of_ball {R : ℝ} (hR : R ≤ 2) {x : Fin D → ℂ} (hx : x ∈ ball (0 : Fin D → ℂ) R)
    (i : Fin D) : ‖x i‖ ≤ 2 := by sorry
