-- Prove2me | Theorems.hex_b4.hex_04.Thm_P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_hermChartPot_const_2ae5083039bf
-- name    : P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_hermChartPot_const_2ae5083039bf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:33:38.182417+00:00
-- url     : https://prove2.me/theorems/b404a304-2c8a-4016-8a26-6c440970be92
-- title:
--   P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt herm Chart Pot const 2ae5083039bf: P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt herm Chart Pot const 2ae5083039bf
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt herm Chart Pot const 2ae5083039bf construction uses the P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt herm Chart Pot const 2ae5083039bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartEnergyDiagonal.lean#L111-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartEnergyDiagonal.lean#L111-L126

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

theorem P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_hermChartPot_const_2ae5083039bf {e : ℕ} {c : ℝ} (hc : 0 < c) (y : Fin e → ℂ) :
    hermChartPot (Matrix.diagonal fun _ : Fin (e + 1) => (c : ℂ)) y =
      hermChartPot (1 : Matrix (Fin (e + 1)) (Fin (e + 1)) ℂ) y + 1 / 2 * Real.log c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartEnergyDiagonalAlt».«hermChartPot_const» := P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_hermChartPot_const_2ae5083039bf
