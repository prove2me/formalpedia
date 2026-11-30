-- Prove2me | Theorems.hex_d4.hex_93.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuDegree_muPoly_isHomogeneous_814b9dce380f
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuDegree_muPoly_isHomogeneous_814b9dce380f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:41:25.209251+00:00
-- url     : https://prove2.me/theorems/d4935b25-ed03-5926-8e24-d177becd8616
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Degree mu Poly is Homogeneous 814b9dce380f: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Degree mu Poly is Homogene
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Degree mu Poly is Homogeneous 814b9dce380f construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Degree mu Poly is Homogeneous 814b9dce380f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuDegree.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuDegree.lean#L16-L17

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_16.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuDegree
import Definitions.hex_bc.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuDegree
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ)
omit [DecidableEq Ψ]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuDegree_muPoly_isHomogeneous_814b9dce380f (j : ℕ) : (muPoly Ψ N j).IsHomogeneous 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagIntMuDegree».«muPoly_isHomogeneous» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuDegree_muPoly_isHomogeneous_814b9dce380f
