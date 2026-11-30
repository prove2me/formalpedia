-- Prove2me | Theorems.hex_88.hex_58.Thm_GlobalTheory_L2Kaehler_isComplete_of_tendsto
-- name    : GlobalTheory.L2Kaehler.isComplete_of_tendsto
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:40:33.941232+00:00
-- url     : https://prove2.me/theorems/88584c79-6ac6-5677-b5cc-231ee08928b3
-- title:
--   L2 Kaehler: is Complete of tendsto
-- statement:
--   The L2 Kaehler construction uses the is Complete of tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsCompleteOfCompactBalls.lean#L128-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsCompleteOfCompactBalls.lean#L128-L131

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
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] {ι : Type*} {La : Type*} [AddCommGroup La]

theorem GlobalTheory.L2Kaehler.isComplete_of_tendsto (A : WeightedAtlas n Y ι La)
    (H : ι → Y → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ u : ℕ → Y, IsCauchySeq A H u → ∃ x, Tendsto u atTop (𝓝 x)) : IsComplete A H := by sorry
