-- Prove2me | Theorems.hex_6e.hex_d9.Thm_GlobalTheory_L2Kaehler_pairBar_dbar
-- name    : GlobalTheory.L2Kaehler.pairBar_dbar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:21:47.624059+00:00
-- url     : https://prove2.me/theorems/6ed939f9-70c2-58be-b2aa-d9bec695ffb1
-- title:
--   L2 Kaehler: pair Bar dbar
-- statement:
--   The L2 Kaehler construction uses the pair Bar dbar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsCompleteOfCompactBalls.lean#L159-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsCompleteOfCompactBalls.lean#L159-L160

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

theorem GlobalTheory.L2Kaehler.pairBar_dbar (A : WeightedAtlas n Y ι La) (u : ι → Y → ℂ) (i : ι) (y : Y)
    (ξ : Fin n → ℂ) : pairBar (dbar A u i y) ξ = A.dbarAt i u y ξ := by sorry
