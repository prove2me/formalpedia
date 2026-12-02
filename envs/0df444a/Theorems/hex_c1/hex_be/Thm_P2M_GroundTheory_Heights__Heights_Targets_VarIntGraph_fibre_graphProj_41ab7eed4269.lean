-- Prove2me | Theorems.hex_c1.hex_be.Thm_P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_fibre_graphProj_41ab7eed4269
-- name    : P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_fibre_graphProj_41ab7eed4269
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:13:15.367625+00:00
-- url     : https://prove2.me/theorems/c1be48a1-1a91-52fb-8ddd-ce4982c2e1f7
-- title:
--   P2 M Ground Theory Heights  Heights Targets Var Int Graph fibre graph Proj 41ab7eed4269: P2 M Ground Theory Heights  Heights Targets Var Int Graph fibre graph Proj 41ab7eed4269
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Var Int Graph fibre graph Proj 41ab7eed4269 construction uses the P2 M Ground Theory Heights  Heights Targets Var Int Graph fibre graph Proj 41ab7eed4269 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PVarIntGraph.lean#L87-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PVarIntGraph.lean#L87-L96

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

theorem P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_fibre_graphProj_41ab7eed4269 (J : Ideal (MvPolynomial (Fin n) ℂ)) (A : Matrix (Fin e) (Fin n) ℂ)
    (p : MvPolynomial (Fin n) ℂ) (y : Fin e → ℂ) :
    fibre (graphIdeal J p) (graphProj A) y = graphPt p '' fibre J A y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«VarIntGraph».«fibre_graphProj» := P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_fibre_graphProj_41ab7eed4269
