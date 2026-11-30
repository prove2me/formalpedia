-- Prove2me | Theorems.hex_ba.hex_50.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_linDeg_muForm_apply_cc44f5ac4add
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_linDeg_muForm_apply_cc44f5ac4add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:31:36.767241+00:00
-- url     : https://prove2.me/theorems/ba500f6e-879a-4f5d-b9ca-458bdeb77c37
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free lin Deg mu Form apply cc44f5ac4add: P2 M Ground Theory Heights  Heights Lower Bound Free lin Deg mu Form apply cc44f5ac4add
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free lin Deg mu Form apply cc44f5ac4add construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free lin Deg mu Form apply cc44f5ac4add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagGrassPush.lean#L78-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagGrassPush.lean#L78-L102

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
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_linDeg_muForm_apply_cc44f5ac4add (τ : Ψ) (i : Fin (N - 1)) :
    linDeg Ψ N (muForm Ψ N j) (τ, i) = if (i : ℕ) + 1 = j then -1 else 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«linDeg_muForm_apply» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_linDeg_muForm_apply_cc44f5ac4add
