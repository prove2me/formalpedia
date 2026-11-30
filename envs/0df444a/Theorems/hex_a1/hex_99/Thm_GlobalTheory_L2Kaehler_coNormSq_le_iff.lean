-- Prove2me | Theorems.hex_a1.hex_99.Thm_GlobalTheory_L2Kaehler_coNormSq_le_iff
-- name    : GlobalTheory.L2Kaehler.coNormSq_le_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:43:41.343134+00:00
-- url     : https://prove2.me/theorems/a1992d9f-bc55-5642-bbaf-74fdc4fad90b
-- title:
--   L2 Kaehler: co Norm Sq le iff
-- statement:
--   The L2 Kaehler construction uses the co Norm Sq le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsCompleteOfCompactBalls.lean#L80-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsCompleteOfCompactBalls.lean#L80-L88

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

theorem GlobalTheory.L2Kaehler.coNormSq_le_iff {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosDef) (v : Fin n → ℂ) {h : ℝ}
    (hh : 0 ≤ h) : coNormSq H v ≤ h ↔ ∀ ξ, ‖pairBar v ξ‖ ^ 2 ≤ h * herm H ξ := by sorry
