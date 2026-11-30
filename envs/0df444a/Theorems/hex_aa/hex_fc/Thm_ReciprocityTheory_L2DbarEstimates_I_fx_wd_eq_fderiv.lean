-- Prove2me | Theorems.hex_aa.hex_fc.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_wd_eq_fderiv
-- name    : ReciprocityTheory.L2DbarEstimates.I.fx_wd_eq_fderiv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:10:40.342125+00:00
-- url     : https://prove2.me/theorems/aafc7ef0-4583-59b6-8557-0ed664afd65b
-- title:
--   I: fx wd eq fderiv
-- statement:
--   The I construction uses the fx wd eq fderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/FixedA.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/FixedA.lean#L11-L16

import Definitions.hex_32.hex_8f.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_HoloClosedNeed
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_2a.hex_47.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.I
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal ContDiff
noncomputable section

theorem ReciprocityTheory.L2DbarEstimates.I.fx_wd_eq_fderiv {n : ℕ} (j : Fin n) (h : V n → ℂ) (y : V n)
    (hy : DifferentiableAt ℂ h y) : wd n j h y = fderiv ℂ h y (bas n j) := by sorry
