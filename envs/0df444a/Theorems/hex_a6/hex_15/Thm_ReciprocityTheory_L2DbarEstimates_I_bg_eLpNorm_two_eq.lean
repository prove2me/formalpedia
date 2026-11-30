-- Prove2me | Theorems.hex_a6.hex_15.Thm_ReciprocityTheory_L2DbarEstimates_I_bg_eLpNorm_two_eq
-- name    : ReciprocityTheory.L2DbarEstimates.I.bg_eLpNorm_two_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:28:16.474711+00:00
-- url     : https://prove2.me/theorems/a61587fb-c6a2-5820-b671-0287d2276eb2
-- title:
--   I: bg e Lp Norm two eq
-- statement:
--   The I construction uses the bg e Lp Norm two eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/Bergman.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/Bergman.lean#L34-L37

import Definitions.hex_32.hex_8f.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_HoloClosedNeed
import Definitions.hex_05.hex_52.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_ChartSymmEventuallyEq
import Definitions.hex_76.hex_66.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_Bergman
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.I
open MeasureTheory Metric Filter Topology
open scoped ENNReal ContDiff NNReal
noncomputable section
variable {M : Type u} [TopologicalSpace M] [MeasurableSpace M]

theorem ReciprocityTheory.L2DbarEstimates.I.bg_eLpNorm_two_eq (n : ℕ) (z : M → V n) (ps : M → ℝ) (hps : Measurable ps) (f : M → ℂ) :
    eLpNorm f 2 (bgMeas n z ps) = wint n z f ps ^ (1/(2:ℝ)) := by sorry
