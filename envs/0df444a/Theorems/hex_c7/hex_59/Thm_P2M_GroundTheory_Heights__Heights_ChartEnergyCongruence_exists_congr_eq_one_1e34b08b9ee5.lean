-- Prove2me | Theorems.hex_c7.hex_59.Thm_P2M_GroundTheory_Heights__Heights_ChartEnergyCongruence_exists_congr_eq_one_1e34b08b9ee5
-- name    : P2M_GroundTheory_Heights__Heights_ChartEnergyCongruence_exists_congr_eq_one_1e34b08b9ee5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:33:28.381462+00:00
-- url     : https://prove2.me/theorems/c7596d81-b7a9-528f-a1fb-4be20d08c5fc
-- title:
--   P2 M Ground Theory Heights  Heights Chart Energy Congruence exists congr eq one 1e34b08b9ee5: P2 M Ground Theory Heights  Heights Chart Energy Congruence exists congr eq one 1e34b08b9ee5
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Energy Congruence exists congr eq one 1e34b08b9ee5 construction uses the P2 M Ground Theory Heights  Heights Chart Energy Congruence exists congr eq one 1e34b08b9ee5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartEnergy.lean#L24-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartEnergy.lean#L24-L53

import Mathlib
import Definitions.hex_ff.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartEnergy
import Definitions.hex_cb.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartEnergyInvariant
import Definitions.hex_6d.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartEnergyDiagonal
import Definitions.hex_9a.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartEnergy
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
open GroundTheory.Heights₂.Heights.ChartEnergyCongruence
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem P2M_GroundTheory_Heights__Heights_ChartEnergyCongruence_exists_congr_eq_one_1e34b08b9ee5 {N : Matrix n n ℂ} (hN : N.PosDef) :
    ∃ C : Matrix n n ℂ, C.det ≠ 0 ∧ Cᴴ * N * C = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartEnergyCongruence».«exists_congr_eq_one» := P2M_GroundTheory_Heights__Heights_ChartEnergyCongruence_exists_congr_eq_one_1e34b08b9ee5
