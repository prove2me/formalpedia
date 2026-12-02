-- Prove2me | Theorems.hex_78.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_isSheetAt_init_ba4332c7ba4f
-- name    : P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_isSheetAt_init_ba4332c7ba4f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:13:26.068857+00:00
-- url     : https://prove2.me/theorems/782dd062-2332-5213-9d09-e6fde78ea722
-- title:
--   P2 M Ground Theory Heights  Heights Targets Var Int Graph is Sheet At init ba4332c7ba4f: P2 M Ground Theory Heights  Heights Targets Var Int Graph is Sheet At init ba4332c7ba4f
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Var Int Graph is Sheet At init ba4332c7ba4f construction uses the P2 M Ground Theory Heights  Heights Targets Var Int Graph is Sheet At init ba4332c7ba4f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PVarIntGraph.lean#L112-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PVarIntGraph.lean#L112-L128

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

theorem P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_isSheetAt_init_ba4332c7ba4f {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin e) (Fin n) ℂ}
    {p : MvPolynomial (Fin n) ℂ} {x : Fin n → ℂ} {s : (Fin e → ℂ) → Fin (n + 1) → ℂ}
    (hs : IsSheetAt (graphIdeal J p) (graphProj A) (graphPt p x) s) :
    IsSheetAt J A x (fun y => Fin.init (s y)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«VarIntGraph».«isSheetAt_init» := P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_isSheetAt_init_ba4332c7ba4f
