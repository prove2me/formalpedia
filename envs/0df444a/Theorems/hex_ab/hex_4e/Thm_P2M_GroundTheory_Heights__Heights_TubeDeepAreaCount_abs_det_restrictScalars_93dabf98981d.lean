-- Prove2me | Theorems.hex_ab.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_abs_det_restrictScalars_93dabf98981d
-- name    : P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_abs_det_restrictScalars_93dabf98981d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:36:17.952135+00:00
-- url     : https://prove2.me/theorems/ab4e41fe-7ab6-5249-b47b-cac2c4bb5870
-- title:
--   P2 M Ground Theory Heights  Heights Tube Deep Area Count abs det restrict Scalars 93dabf98981d: P2 M Ground Theory Heights  Heights Tube Deep Area Count abs det restrict Scalars 93dabf98981d
-- statement:
--   The P2 M Ground Theory Heights  Heights Tube Deep Area Count abs det restrict Scalars 93dabf98981d construction uses the P2 M Ground Theory Heights  Heights Tube Deep Area Count abs det restrict Scalars 93dabf98981d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PTubeDeepAreaCount.lean#L53-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PTubeDeepAreaCount.lean#L53-L58

import Mathlib
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_74.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StTubeDeepAreaCount
import Definitions.hex_de.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StIsolatedPointsCount
import Definitions.hex_51.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetAreaCompare
import Definitions.hex_2a.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaMultiplicityWeight
import Definitions.hex_68.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PTubeDeepAreaCount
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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.TubeDeepAreaCount
variable {n d : ℕ}

theorem P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_abs_det_restrictScalars_93dabf98981d {m : ℕ} (L : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)) :
    |(L.restrictScalars ℝ).det| = ‖L.det‖ ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TubeDeepAreaCount».«abs_det_restrictScalars» := P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_abs_det_restrictScalars_93dabf98981d
