-- Prove2me | Theorems.hex_d6.hex_28.Thm_P2M_GroundTheory_Heights__Heights_isFiniteProjection_tailProj_aac71c998a6b
-- name    : P2M_GroundTheory_Heights__Heights_isFiniteProjection_tailProj_aac71c998a6b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:37:16.487128+00:00
-- url     : https://prove2.me/theorems/d62812c0-b50c-51fa-9a49-abcbbb587578
-- title:
--   P2 M Ground Theory Heights  Heights is Finite Projection tail Proj aac71c998a6b: P2 M Ground Theory Heights  Heights is Finite Projection tail Proj aac71c998a6b
-- statement:
--   The P2 M Ground Theory Heights  Heights is Finite Projection tail Proj aac71c998a6b construction uses the P2 M Ground Theory Heights  Heights is Finite Projection tail Proj aac71c998a6b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L46-L50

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

theorem P2M_GroundTheory_Heights__Heights_isFiniteProjection_tailProj_aac71c998a6b (e : ℕ) : IsFiniteProjection (affChartIdeal e) (tailProj e) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«isFiniteProjection_tailProj» := P2M_GroundTheory_Heights__Heights_isFiniteProjection_tailProj_aac71c998a6b
