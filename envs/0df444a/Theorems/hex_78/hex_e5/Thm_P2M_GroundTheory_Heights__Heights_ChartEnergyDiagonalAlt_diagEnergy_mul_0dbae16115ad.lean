-- Prove2me | Theorems.hex_78.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_diagEnergy_mul_0dbae16115ad
-- name    : P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_diagEnergy_mul_0dbae16115ad
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:33:29.53263+00:00
-- url     : https://prove2.me/theorems/78e58e91-8424-4964-857b-91d8c5fa2ca7
-- title:
--   P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt diag Energy mul 0dbae16115ad: P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt diag Energy mul 0dbae16115ad
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt diag Energy mul 0dbae16115ad construction uses the P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt diag Energy mul 0dbae16115ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartEnergyDiagonal.lean#L35-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartEnergyDiagonal.lean#L35-L69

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

theorem P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_diagEnergy_mul_0dbae16115ad (hI : ChartEnergyLinearInvariant.Statement) (hC : ChartEnergyCocycle.Statement)
    {e : ℕ} {l l' : Fin (e + 1) → ℝ} (hl : ∀ j, 0 < l j) (hl' : ∀ j, 0 < l' j) :
    diagEnergy (l * l') = diagEnergy l + diagEnergy l' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartEnergyDiagonalAlt».«diagEnergy_mul» := P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_diagEnergy_mul_0dbae16115ad
