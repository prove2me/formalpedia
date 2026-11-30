-- Prove2me | Theorems.hex_5c.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_diag_congr_687195815fb3
-- name    : P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_diag_congr_687195815fb3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:33:37.742784+00:00
-- url     : https://prove2.me/theorems/5ce4e620-8c04-4c14-9ca5-84c8dfbeb311
-- title:
--   P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt diag congr 687195815fb3: P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt diag congr 687195815fb3
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt diag congr 687195815fb3 construction uses the P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt diag congr 687195815fb3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartEnergyDiagonal.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartEnergyDiagonal.lean#L24-L33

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

theorem P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_diag_congr_687195815fb3 {e : ℕ} (s d : Fin (e + 1) → ℝ) :
    (Matrix.diagonal fun j => (s j : ℂ))ᴴ * Matrix.diagonal (fun j => (d j : ℂ)) *
        Matrix.diagonal (fun j => (s j : ℂ)) =
      Matrix.diagonal fun j => ((s j * d j * s j : ℝ) : ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartEnergyDiagonalAlt».«diag_congr» := P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_diag_congr_687195815fb3
