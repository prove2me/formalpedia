-- Prove2me | Theorems.hex_85.hex_04.Thm_P2M_GroundTheory_Heights__Heights_mem_zeroSet_affChartIdeal_3511a2d30686
-- name    : P2M_GroundTheory_Heights__Heights_mem_zeroSet_affChartIdeal_3511a2d30686
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T08:55:52.352045+00:00
-- url     : https://prove2.me/theorems/85042dcc-1fb2-4528-a5bd-fcbb35722ec0
-- title:
--   P2 M Ground Theory Heights  Heights mem zero Set aff Chart Ideal 3511a2d30686: P2 M Ground Theory Heights  Heights mem zero Set aff Chart Ideal 3511a2d30686
-- statement:
--   The P2 M Ground Theory Heights  Heights mem zero Set aff Chart Ideal 3511a2d30686 construction uses the P2 M Ground Theory Heights  Heights mem zero Set aff Chart Ideal 3511a2d30686 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L62-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L62-L69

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

theorem P2M_GroundTheory_Heights__Heights_mem_zeroSet_affChartIdeal_3511a2d30686 {e : ℕ} (x : Fin (e + 1) → ℂ) : x ∈ zeroSet (affChartIdeal e) ↔ x 0 = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«mem_zeroSet_affChartIdeal» := P2M_GroundTheory_Heights__Heights_mem_zeroSet_affChartIdeal_3511a2d30686
