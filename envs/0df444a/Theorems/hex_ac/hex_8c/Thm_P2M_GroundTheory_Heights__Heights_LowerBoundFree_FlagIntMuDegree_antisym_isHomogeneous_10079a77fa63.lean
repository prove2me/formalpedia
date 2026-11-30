-- Prove2me | Theorems.hex_ac.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuDegree_antisym_isHomogeneous_10079a77fa63
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuDegree_antisym_isHomogeneous_10079a77fa63
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:41:19.36886+00:00
-- url     : https://prove2.me/theorems/ac8c8617-f746-4475-97b6-a3bad58e4e56
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Degree antisym is Homogeneous 10079a77fa63: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Degree antisym is Homogene
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Degree antisym is Homogeneous 10079a77fa63 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Degree antisym is Homogeneous 10079a77fa63 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuDegree.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuDegree.lean#L19-L22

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuDegree_antisym_isHomogeneous_10079a77fa63 {P : RootPoly Ψ N} {m : ℕ} (hP : P.IsHomogeneous m) :
    (antisym Ψ N P).IsHomogeneous m := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagIntMuDegree».«antisym_isHomogeneous» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuDegree_antisym_isHomogeneous_10079a77fa63
