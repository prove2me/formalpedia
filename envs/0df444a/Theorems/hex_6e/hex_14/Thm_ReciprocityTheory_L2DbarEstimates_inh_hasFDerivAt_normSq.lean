-- Prove2me | Theorems.hex_6e.hex_14.Thm_ReciprocityTheory_L2DbarEstimates_inh_hasFDerivAt_normSq
-- name    : ReciprocityTheory.L2DbarEstimates.inh_hasFDerivAt_normSq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:00:01.548943+00:00
-- url     : https://prove2.me/theorems/6e14f986-148e-4e1d-936c-e9e19da117f3
-- title:
--   L2 Dbar Estimates: inh has FDeriv At norm Sq
-- statement:
--   The L2 Dbar Estimates construction uses the inh has FDeriv At norm Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/ChartDerivatives/InhHasFDerivAtNormSq.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/ChartDerivatives/InhHasFDerivAtNormSq.lean#L11-L14

import Definitions.hex_59.hex_37.Def_ReciprocityTheory_L2DbarEstimates_JacobianInterpolationStatement
import Definitions.hex_d2.hex_fd.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_TsupportDbSubset
import Definitions.hex_24.hex_96.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_InhHasFDerivAtNormSq
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates
open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal
noncomputable section

theorem ReciprocityTheory.L2DbarEstimates.inh_hasFDerivAt_normSq (n : ℕ) (y : V n) :
    HasFDerivAt (fun y : V n => ((‖y‖ ^ 2 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (2 • innerSL ℝ y)) y := by sorry
