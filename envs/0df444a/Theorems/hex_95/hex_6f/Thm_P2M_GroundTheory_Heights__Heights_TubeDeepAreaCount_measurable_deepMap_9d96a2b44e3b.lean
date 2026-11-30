-- Prove2me | Theorems.hex_95.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_measurable_deepMap_9d96a2b44e3b
-- name    : P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_measurable_deepMap_9d96a2b44e3b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:36:17.390228+00:00
-- url     : https://prove2.me/theorems/956fad3a-c74f-50ac-981d-57e51326b455
-- title:
--   P2 M Ground Theory Heights  Heights Tube Deep Area Count measurable deep Map 9d96a2b44e3b: P2 M Ground Theory Heights  Heights Tube Deep Area Count measurable deep Map 9d96a2b44e3b
-- statement:
--   The P2 M Ground Theory Heights  Heights Tube Deep Area Count measurable deep Map 9d96a2b44e3b construction uses the P2 M Ground Theory Heights  Heights Tube Deep Area Count measurable deep Map 9d96a2b44e3b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PTubeDeepAreaCount.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PTubeDeepAreaCount.lean#L40-L47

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

theorem P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_measurable_deepMap_9d96a2b44e3b (P : MvPolynomial (Fin (d + 1)) ℂ) {s : (Fin (d + 1) → ℂ) → Fin n → ℂ}
    (I : Fin d → Fin n) (hs : Measurable s) : Measurable (deepMap P s I) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TubeDeepAreaCount».«measurable_deepMap» := P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_measurable_deepMap_9d96a2b44e3b
