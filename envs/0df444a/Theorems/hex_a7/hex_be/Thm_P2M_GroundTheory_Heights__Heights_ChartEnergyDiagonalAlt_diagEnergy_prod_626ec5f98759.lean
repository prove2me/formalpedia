-- Prove2me | Theorems.hex_a7.hex_be.Thm_P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_diagEnergy_prod_626ec5f98759
-- name    : P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_diagEnergy_prod_626ec5f98759
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:33:17.674185+00:00
-- url     : https://prove2.me/theorems/a7be1e35-bf92-5625-bdbd-ee2cebeb0d5e
-- title:
--   P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt diag Energy prod 626ec5f98759: P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt diag Energy prod 626ec5f98759
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt diag Energy prod 626ec5f98759 construction uses the P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt diag Energy prod 626ec5f98759 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartEnergyDiagonal.lean#L161-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartEnergyDiagonal.lean#L161-L169

import Mathlib
import Definitions.hex_6d.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartEnergyDiagonal
import Definitions.hex_cb.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartEnergyInvariant
import Definitions.hex_94.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartEnergyCocycle
import Definitions.hex_c9.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartEnergyDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo Matrix MeasureTheory
open scoped ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.ChartEnergyDiagonalAlt

theorem P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_diagEnergy_prod_626ec5f98759 (hI : ChartEnergyLinearInvariant.Statement) (hC : ChartEnergyCocycle.Statement)
    {e : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Fin (e + 1) → ℝ) (hf : ∀ t j, 0 < f t j) :
    diagEnergy (∏ t ∈ s, f t) = ∑ t ∈ s, diagEnergy (f t) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartEnergyDiagonalAlt».«diagEnergy_prod» := P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_diagEnergy_prod_626ec5f98759
