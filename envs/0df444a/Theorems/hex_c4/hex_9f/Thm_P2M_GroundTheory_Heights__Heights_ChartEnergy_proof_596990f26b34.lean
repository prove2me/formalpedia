-- Prove2me | Theorems.hex_c4.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_ChartEnergy_proof_596990f26b34
-- name    : P2M_GroundTheory_Heights__Heights_ChartEnergy_proof_596990f26b34
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:35:28.06214+00:00
-- url     : https://prove2.me/theorems/c49f740b-aa02-52d6-b847-c578e977c04c
-- title:
--   P2 M Ground Theory Heights  Heights Chart Energy proof 596990f26b34: P2 M Ground Theory Heights  Heights Chart Energy proof 596990f26b34
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Energy proof 596990f26b34 construction uses the P2 M Ground Theory Heights  Heights Chart Energy proof 596990f26b34 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartEnergy.lean#L64-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartEnergy.lean#L64-L104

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
open ChartEnergyCongruence

theorem P2M_GroundTheory_Heights__Heights_ChartEnergy_proof_596990f26b34 (hI : ChartEnergyLinearInvariant.Statement) (hD : ChartEnergyDiagonal.Statement) :
    ChartEnergy.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartEnergy».«proof» := P2M_GroundTheory_Heights__Heights_ChartEnergy_proof_596990f26b34
