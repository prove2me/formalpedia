-- Prove2me | Theorems.hex_bf.hex_63.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_linForm_muForm_327682b2b5aa
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_linForm_muForm_327682b2b5aa
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:53:20.261887+00:00
-- url     : https://prove2.me/theorems/bf6329dc-cefb-4cd2-b58d-c9ad0636e82e
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free lin Form mu Form 327682b2b5aa: P2 M Ground Theory Heights  Heights Lower Bound Free lin Form mu Form 327682b2b5aa
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free lin Form mu Form 327682b2b5aa construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free lin Form mu Form 327682b2b5aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagGrassPush.lean#L147-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagGrassPush.lean#L147-L151

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_7c.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PfAtZero
import Definitions.hex_2a.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagGrassPush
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ)
omit [DecidableEq Ψ]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_linForm_muForm_327682b2b5aa : linForm Ψ N (muForm Ψ N j) = muPoly Ψ N j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«linForm_muForm» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_linForm_muForm_327682b2b5aa
