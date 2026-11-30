-- Prove2me | Theorems.hex_79.hex_13.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_linDeg_muForm_567c7d9e0957
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_linDeg_muForm_567c7d9e0957
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:52:50.282449+00:00
-- url     : https://prove2.me/theorems/7913d192-b184-5c74-8945-b5ab64942825
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free lin Deg mu Form 567c7d9e0957: P2 M Ground Theory Heights  Heights Lower Bound Free lin Deg mu Form 567c7d9e0957
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free lin Deg mu Form 567c7d9e0957 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free lin Deg mu Form 567c7d9e0957 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagGrassPush.lean#L104-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagGrassPush.lean#L104-L121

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_linDeg_muForm_567c7d9e0957 (hj : 1 ≤ j) (hjN : j ≤ N - 1) :
    linDeg Ψ N (muForm Ψ N j) = pullDeg (grFlKappa Ψ N j hj hjN) (fun _ => -1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«linDeg_muForm» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_linDeg_muForm_567c7d9e0957
