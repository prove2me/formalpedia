-- Prove2me | Theorems.hex_bc.hex_0c.Thm_GlobalTheory_L2Kaehler_coNormSq_eq_herm
-- name    : GlobalTheory.L2Kaehler.coNormSq_eq_herm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:50:13.249051+00:00
-- url     : https://prove2.me/theorems/bc0c05f1-37c2-53ea-b6c0-8205f255b95f
-- title:
--   L2 Kaehler: co Norm Sq eq herm
-- statement:
--   The L2 Kaehler construction uses the co Norm Sq eq herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsCompleteOfCompactBalls.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsCompleteOfCompactBalls.lean#L31-L32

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

theorem GlobalTheory.L2Kaehler.coNormSq_eq_herm (H : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    coNormSq H v = herm H⁻¹ v := by sorry
