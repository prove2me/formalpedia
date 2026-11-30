-- Prove2me | Theorems.hex_75.hex_03.Thm_GlobalTheory_L2Kaehler_norm_pairBar_sq_le
-- name    : GlobalTheory.L2Kaehler.norm_pairBar_sq_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:20:13.775155+00:00
-- url     : https://prove2.me/theorems/750330a1-79a4-5afa-8b52-53da840bca99
-- title:
--   L2 Kaehler: norm pair Bar sq le
-- statement:
--   The L2 Kaehler construction uses the norm pair Bar sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsCompleteOfCompactBalls.lean#L63-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsCompleteOfCompactBalls.lean#L63-L78

import Mathlib
import Definitions.hex_e9.hex_5b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_EuclideanAtlasPointwiseNormSqUnitSection
import Definitions.hex_41.hex_ea.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxF
import Definitions.hex_da.hex_a8.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_CommFderivApply
import Definitions.hex_61.hex_ca.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompleteOfCompactBalls_ec0e3d2d5aa980ac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.L2Kaehler
open MeasureTheory Filter Topology ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open scoped ContDiff ENNReal Matrix ComplexOrder
noncomputable section
variable {n : ℕ}

theorem GlobalTheory.L2Kaehler.norm_pairBar_sq_le {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosDef) (v ξ : Fin n → ℂ) :
    ‖pairBar v ξ‖ ^ 2 ≤ coNormSq H v * herm H ξ := by sorry
