-- Prove2me | Theorems.hex_86.hex_38.Thm_P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_diagEnergy_const_e86b17b65b5f
-- name    : P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_diagEnergy_const_e86b17b65b5f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:31:47.284028+00:00
-- url     : https://prove2.me/theorems/8638b3da-9925-5477-b865-82ac5f53eb90
-- title:
--   P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt diag Energy const e86b17b65b5f: P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt diag Energy const e86b17b65b5f
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt diag Energy const e86b17b65b5f construction uses the P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt diag Energy const e86b17b65b5f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartEnergyDiagonal.lean#L128-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartEnergyDiagonal.lean#L128-L155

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

theorem P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_diagEnergy_const_e86b17b65b5f {e : ℕ} {c : ℝ} (hc : 0 < c) :
    diagEnergy (fun _ : Fin (e + 1) => c) =
      (e + 1) * (1 / 2 * Real.log c) * chartMass (1 : Matrix (Fin (e + 1)) (Fin (e + 1)) ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartEnergyDiagonalAlt».«diagEnergy_const» := P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_diagEnergy_const_e86b17b65b5f
