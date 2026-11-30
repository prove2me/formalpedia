-- Prove2me | Theorems.hex_bc.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_diag_posDef_5b69b0b22872
-- name    : P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_diag_posDef_5b69b0b22872
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:31:51.27345+00:00
-- url     : https://prove2.me/theorems/bce00184-cf2e-5e64-91a3-82af5403b5f0
-- title:
--   P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt diag pos Def 5b69b0b22872: P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt diag pos Def 5b69b0b22872
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt diag pos Def 5b69b0b22872 construction uses the P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt diag pos Def 5b69b0b22872 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartEnergyDiagonal.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartEnergyDiagonal.lean#L20-L22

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

theorem P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_diag_posDef_5b69b0b22872 {e : ℕ} {l : Fin (e + 1) → ℝ} (hl : ∀ j, 0 < l j) :
    (Matrix.diagonal fun j => (l j : ℂ)).PosDef := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartEnergyDiagonalAlt».«diag_posDef» := P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_diag_posDef_5b69b0b22872
