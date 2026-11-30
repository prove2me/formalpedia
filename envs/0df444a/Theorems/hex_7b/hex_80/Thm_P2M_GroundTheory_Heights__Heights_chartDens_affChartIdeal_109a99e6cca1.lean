-- Prove2me | Theorems.hex_7b.hex_80.Thm_P2M_GroundTheory_Heights__Heights_chartDens_affChartIdeal_109a99e6cca1
-- name    : P2M_GroundTheory_Heights__Heights_chartDens_affChartIdeal_109a99e6cca1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:37:20.897901+00:00
-- url     : https://prove2.me/theorems/7b808fe5-2407-58c9-8ed0-638903f37f92
-- title:
--   P2 M Ground Theory Heights  Heights chart Dens aff Chart Ideal 109a99e6cca1: P2 M Ground Theory Heights  Heights chart Dens aff Chart Ideal 109a99e6cca1
-- statement:
--   The P2 M Ground Theory Heights  Heights chart Dens aff Chart Ideal 109a99e6cca1 construction uses the P2 M Ground Theory Heights  Heights chart Dens aff Chart Ideal 109a99e6cca1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L166-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L166-L172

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

theorem P2M_GroundTheory_Heights__Heights_chartDens_affChartIdeal_109a99e6cca1 {e : ℕ} (y : Fin e → ℂ) :
    chartDens (affChartIdeal e) (tailProj e) (fun _ => 1)
      (fun _ x => Real.log ((HermNorm.std (e + 1)).dualNorm x)) y = fsChartDens e y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«chartDens_affChartIdeal» := P2M_GroundTheory_Heights__Heights_chartDens_affChartIdeal_109a99e6cca1
