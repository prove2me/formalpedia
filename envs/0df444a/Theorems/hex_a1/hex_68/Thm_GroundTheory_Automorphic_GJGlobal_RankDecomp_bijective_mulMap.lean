-- Prove2me | Theorems.hex_a1.hex_68.Thm_GroundTheory_Automorphic_GJGlobal_RankDecomp_bijective_mulMap
-- name    : GroundTheory.Automorphic.GJGlobal.RankDecomp.bijective_mulMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:51:05.300353+00:00
-- url     : https://prove2.me/theorems/a16847c3-4035-4bc8-ad6b-6b39a4db20c0
-- title:
--   Rank Decomp: bijective mul Map
-- statement:
--   The Rank Decomp construction uses the bijective mul Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldRank.lean#L211-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldRank.lean#L211-L265

import Mathlib
import Definitions.hex_93.hex_4b.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_SingleMemInitialCoordSubspace
import Definitions.hex_b6.hex_62.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Function Module
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
open GroundTheory.Automorphic.GJGlobal.RankDecomp
variable {K : Type*} [Field K] {n : ℕ} (k : ℕ)
variable {k}

theorem GroundTheory.Automorphic.GJGlobal.RankDecomp.bijective_mulMap (hk : k ≤ n) {S : Set (GL (Fin n) K)}
    (hS : ∀ γ₀ : GL (Fin n) K, ∃! p : parabolic (K := K) (n := n) k, (p : GL (Fin n) K) * γ₀ ∈ S) :
    Bijective (mulMap k S) := by sorry
