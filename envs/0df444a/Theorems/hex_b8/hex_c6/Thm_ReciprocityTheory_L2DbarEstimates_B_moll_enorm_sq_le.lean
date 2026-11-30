-- Prove2me | Theorems.hex_b8.hex_c6.Thm_ReciprocityTheory_L2DbarEstimates_B_moll_enorm_sq_le
-- name    : ReciprocityTheory.L2DbarEstimates.B.moll_enorm_sq_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T10:54:35.909226+00:00
-- url     : https://prove2.me/theorems/b8c61fe5-febc-4c95-8a43-66afc1804d1c
-- title:
--   B: moll enorm sq le
-- statement:
--   The B construction uses the moll enorm sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/Mollifiers/MollEnormSqLe.lean#L16-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/Mollifiers/MollEnormSqLe.lean#L16-L58

import Definitions.hex_52.hex_e0.Def_ReciprocityTheory_L2DbarEstimates_Mollifiers_HasCompactSupport
import Definitions.hex_ba.hex_ba.Def_ReciprocityTheory_L2DbarEstimates_Mollifiers_MollEnormSqLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.B
open MeasureTheory Filter Topology Set Metric
open scoped Convolution ContDiff ENNReal Pointwise

theorem ReciprocityTheory.L2DbarEstimates.B.moll_enorm_sq_le (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (K : Kernel E μ) {u : E → ℂ} (hu : AEStronglyMeasurable u μ)
    (x : E) :
    ‖moll K u x‖ₑ ^ 2 ≤ ∫⁻ t, ENNReal.ofReal (K.toFun t) * ‖u (x - t)‖ₑ ^ 2 ∂μ := by sorry
