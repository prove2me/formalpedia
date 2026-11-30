-- Prove2me | Theorems.hex_4d.hex_be.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_otNorm_eq_wint
-- name    : ReciprocityTheory.L2DbarEstimates.I.fx_otNorm_eq_wint
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:10:37.485026+00:00
-- url     : https://prove2.me/theorems/4dbe57b2-cf4c-5105-95a7-9c91037b8610
-- title:
--   I: fx ot Norm eq wint
-- statement:
--   The I construction uses the fx ot Norm eq wint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/FixedA.lean#L480-L485
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/FixedA.lean#L480-L485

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

theorem ReciprocityTheory.L2DbarEstimates.I.fx_otNorm_eq_wint {M : Type*} [MeasurableSpace M] (n : ℕ) (z : M → V n) (ph ph2 : M → ℝ)
    (j : ℕ) (F : M → ℂ) :
    otNorm n z ph ph2 j F = wint n z F (fun x => ph2 x + ((n : ℝ) + j) * ph x) := by sorry
