-- Prove2me | Theorems.hex_4c.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuDegree_rhoMono_degree_f73329477af9
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuDegree_rhoMono_degree_f73329477af9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:41:28.725929+00:00
-- url     : https://prove2.me/theorems/4cc1d3dd-2fc4-541c-bc67-b5917fc6f532
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Degree rho Mono degree f73329477af9: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Degree rho Mono degree f73329477a
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Degree rho Mono degree f73329477af9 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Degree rho Mono degree f73329477af9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuDegree.lean#L35-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuDegree.lean#L35-L47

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuDegree_rhoMono_degree_f73329477af9 (j : ℕ) (hj : j ≤ N) :
    (rhoMono Ψ N).degree = dimN Ψ N j + (rhoBlock Ψ N j).degree := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagIntMuDegree».«rhoMono_degree» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuDegree_rhoMono_degree_f73329477af9
