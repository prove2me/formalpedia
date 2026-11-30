-- Prove2me | Theorems.hex_4c.hex_30.Thm_P2M_GroundTheory_Heights__Heights_ChartEnergyCongruence_det_ne_zero_of_star_mul_self_ce4486efd0a1
-- name    : P2M_GroundTheory_Heights__Heights_ChartEnergyCongruence_det_ne_zero_of_star_mul_self_ce4486efd0a1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:30:55.823789+00:00
-- url     : https://prove2.me/theorems/4c30fbb6-9c43-5c6d-bc45-3701d4200448
-- title:
--   P2 M Ground Theory Heights  Heights Chart Energy Congruence det ne zero of star mul self ce4486efd0a1: P2 M Ground Theory Heights  Heights Chart Energy Congruence det ne zero of star mul self ce4486ef
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Energy Congruence det ne zero of star mul self ce4486efd0a1 construction uses the P2 M Ground Theory Heights  Heights Chart Energy Congruence det ne zero of star mul self ce4486efd0a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartEnergy.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartEnergy.lean#L18-L22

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

theorem P2M_GroundTheory_Heights__Heights_ChartEnergyCongruence_det_ne_zero_of_star_mul_self_ce4486efd0a1 {U : Matrix n n ℂ} (hU : star U * U = 1) : U.det ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartEnergyCongruence».«det_ne_zero_of_star_mul_self» := P2M_GroundTheory_Heights__Heights_ChartEnergyCongruence_det_ne_zero_of_star_mul_self_ce4486efd0a1
