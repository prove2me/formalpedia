-- Prove2me | Theorems.hex_6f.hex_73.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuDegree_sum_fin_ite_7f74a7ff87a1
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuDegree_sum_fin_ite_7f74a7ff87a1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:41:24.582385+00:00
-- url     : https://prove2.me/theorems/6f7395a9-6adc-5216-97ca-619dcd6f8ff3
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Degree sum fin ite 7f74a7ff87a1: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Degree sum fin ite 7f74a7ff87a1
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Degree sum fin ite 7f74a7ff87a1 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Degree sum fin ite 7f74a7ff87a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuDegree.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuDegree.lean#L26-L31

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuDegree_sum_fin_ite_7f74a7ff87a1 (j : ℕ) (hj : j ≤ N) :
    (∑ i : Fin N, if (i : ℕ) < j then N - j else 0) = j * (N - j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagIntMuDegree».«sum_fin_ite» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuDegree_sum_fin_ite_7f74a7ff87a1
