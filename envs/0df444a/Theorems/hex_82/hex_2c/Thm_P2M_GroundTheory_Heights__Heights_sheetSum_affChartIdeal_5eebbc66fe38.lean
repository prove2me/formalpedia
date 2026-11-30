-- Prove2me | Theorems.hex_82.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_sheetSum_affChartIdeal_5eebbc66fe38
-- name    : P2M_GroundTheory_Heights__Heights_sheetSum_affChartIdeal_5eebbc66fe38
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:20:18.905065+00:00
-- url     : https://prove2.me/theorems/822c34a4-3877-5a56-939e-e691167c5335
-- title:
--   P2 M Ground Theory Heights  Heights sheet Sum aff Chart Ideal 5eebbc66fe38: P2 M Ground Theory Heights  Heights sheet Sum aff Chart Ideal 5eebbc66fe38
-- statement:
--   The P2 M Ground Theory Heights  Heights sheet Sum aff Chart Ideal 5eebbc66fe38 construction uses the P2 M Ground Theory Heights  Heights sheet Sum aff Chart Ideal 5eebbc66fe38 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L114-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L114-L122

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

theorem P2M_GroundTheory_Heights__Heights_sheetSum_affChartIdeal_5eebbc66fe38 {e : ℕ} (F : (Fin (e + 1) → ℂ) → ((Fin e → ℂ) → Fin (e + 1) → ℂ) → ℝ)
    (y : Fin e → ℂ) (hF : ∀ s, s =ᶠ[𝓝 y] (fun y' => (Fin.cons 1 y' : Fin (e + 1) → ℂ)) →
      F (Fin.cons 1 y) s = F (Fin.cons 1 y) fun y' => Fin.cons 1 y') :
    sheetSum (affChartIdeal e) (tailProj e) F y = F (Fin.cons 1 y) fun y' => Fin.cons 1 y' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«sheetSum_affChartIdeal» := P2M_GroundTheory_Heights__Heights_sheetSum_affChartIdeal_5eebbc66fe38
