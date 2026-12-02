-- Prove2me | Theorems.hex_a8.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_graphHom_comp_pullback_25d9edbefbdc
-- name    : P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_graphHom_comp_pullback_25d9edbefbdc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:13:15.264301+00:00
-- url     : https://prove2.me/theorems/a8bbeba3-55a4-598e-b602-bd200eef4000
-- title:
--   P2 M Ground Theory Heights  Heights Targets Var Int Graph graph Hom comp pullback 25d9edbefbdc: P2 M Ground Theory Heights  Heights Targets Var Int Graph graph Hom comp pullback 25d9edbefbdc
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Var Int Graph graph Hom comp pullback 25d9edbefbdc construction uses the P2 M Ground Theory Heights  Heights Targets Var Int Graph graph Hom comp pullback 25d9edbefbdc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PVarIntGraph.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PVarIntGraph.lean#L55-L59

import Mathlib
import Definitions.hex_ed.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StVarIntGraphInt
import Definitions.hex_8f.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVarIntAdd
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_88.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLinearNoetherNormalization
import Definitions.hex_0f.hex_83.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_CovLog
import Definitions.hex_c8.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PVarIntGraph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial MeasureTheory Matrix Filter Topology
open GroundTheory.Heights₂.Heights (varInt SmoothNear chartInt chartDens chartAbsDens sheetSum IsSheetAt)
open GroundTheory.Heights₂.Heights.ComplexSets (zeroSet fibre IsFiniteProjection projHom pullback linPoly)
open GroundTheory.Heights₂.Heights.Targets.VarIntGraph
variable {n e : ℕ}

theorem P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_graphHom_comp_pullback_25d9edbefbdc (A : Matrix (Fin e) (Fin n) ℂ) (p : MvPolynomial (Fin n) ℂ) :
    (graphHom p).comp (pullback (graphProj A)) = pullback A := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«VarIntGraph».«graphHom_comp_pullback» := P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_graphHom_comp_pullback_25d9edbefbdc
