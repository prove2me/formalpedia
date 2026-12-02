-- Prove2me | Theorems.hex_6a.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_graphProj_mulVec_graphPt_7e3e883c325a
-- name    : P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_graphProj_mulVec_graphPt_7e3e883c325a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:45:50.761377+00:00
-- url     : https://prove2.me/theorems/6aad86cb-9ca1-5ef7-9c15-f7b33bd95161
-- title:
--   P2 M Ground Theory Heights  Heights Targets Var Int Graph graph Proj mul Vec graph Pt 7e3e883c325a: P2 M Ground Theory Heights  Heights Targets Var Int Graph graph Proj mul Vec graph Pt 7e3e883c325a
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Var Int Graph graph Proj mul Vec graph Pt 7e3e883c325a construction uses the P2 M Ground Theory Heights  Heights Targets Var Int Graph graph Proj mul Vec graph Pt 7e3e883c325a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PVarIntGraph.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PVarIntGraph.lean#L29-L31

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

theorem P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_graphProj_mulVec_graphPt_7e3e883c325a (A : Matrix (Fin e) (Fin n) ℂ) (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    graphProj A *ᵥ graphPt p x = A *ᵥ x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«VarIntGraph».«graphProj_mulVec_graphPt» := P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_graphProj_mulVec_graphPt_7e3e883c325a
