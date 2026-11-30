-- Prove2me | Theorems.hex_5f.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_DualMetricEnergyAlt_log_det_re_sub_2eb4f0b56677
-- name    : P2M_GroundTheory_Heights__Heights_DualMetricEnergyAlt_log_det_re_sub_2eb4f0b56677
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:41:06.641189+00:00
-- url     : https://prove2.me/theorems/5f1a006d-c546-5fcf-af93-64c84049ed72
-- title:
--   P2 M Ground Theory Heights  Heights Dual Metric Energy Alt log det re sub 2eb4f0b56677: P2 M Ground Theory Heights  Heights Dual Metric Energy Alt log det re sub 2eb4f0b56677
-- statement:
--   The P2 M Ground Theory Heights  Heights Dual Metric Energy Alt log det re sub 2eb4f0b56677 construction uses the P2 M Ground Theory Heights  Heights Dual Metric Energy Alt log det re sub 2eb4f0b56677 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualMetricEnergy.lean#L16-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualMetricEnergy.lean#L16-L31

import Mathlib
import Definitions.hex_af.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualEnergy
import Definitions.hex_96.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualEnergyCharts
import Definitions.hex_ff.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartEnergy
import Definitions.hex_a1.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartMass
import Definitions.hex_33.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsGrassGeomDegChart
import Definitions.hex_1c.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualMetricEnergy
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
open ReciprocityTheory.ChartRestriction.G.Geo NumberField Matrix
open scoped ComplexOrder
open GroundTheory.Heights₂.Heights.DualMetricEnergyAlt

theorem P2M_GroundTheory_Heights__Heights_DualMetricEnergyAlt_log_det_re_sub_2eb4f0b56677 {m : Type} [Fintype m] [DecidableEq m] {H A : Matrix m m ℂ} (hH : H.PosDef)
    (hA : Function.Bijective A.mulVec) :
    Real.log (Aᴴ * H * A).det.re - Real.log (Aᴴ * A).det.re = Real.log H.det.re := by sorry

alias «GroundTheory».«Heights₂».«Heights».«DualMetricEnergyAlt».«log_det_re_sub» := P2M_GroundTheory_Heights__Heights_DualMetricEnergyAlt_log_det_re_sub_2eb4f0b56677
