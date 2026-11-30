-- Prove2me | Theorems.hex_60.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_fsChartDens_nonneg_a66d1bfafc11
-- name    : P2M_GroundTheory_Heights__Heights_fsChartDens_nonneg_a66d1bfafc11
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:37:11.170911+00:00
-- url     : https://prove2.me/theorems/603d1aa8-0390-51df-b79b-425251b624bb
-- title:
--   P2 M Ground Theory Heights  Heights fs Chart Dens nonneg a66d1bfafc11: P2 M Ground Theory Heights  Heights fs Chart Dens nonneg a66d1bfafc11
-- statement:
--   The P2 M Ground Theory Heights  Heights fs Chart Dens nonneg a66d1bfafc11 construction uses the P2 M Ground Theory Heights  Heights fs Chart Dens nonneg a66d1bfafc11 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L150-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L150-L154

import Mathlib
import Definitions.hex_e6.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StPlaneSliceMass
import Definitions.hex_af.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PFubiniStudyChartDensity
import Definitions.hex_da.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStA
import Definitions.hex_67.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPlaneSliceMass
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
open MvPolynomial MeasureTheory Filter Topology ComplexSets
open scoped ContDiff Matrix
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_fsChartDens_nonneg_a66d1bfafc11 {e : ℕ} (y : Fin e → ℂ) : 0 ≤ fsChartDens e y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«fsChartDens_nonneg» := P2M_GroundTheory_Heights__Heights_fsChartDens_nonneg_a66d1bfafc11
