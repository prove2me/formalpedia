-- Prove2me | Theorems.hex_9c.hex_e8.Thm_GroundTheory_Automorphic_GJGlobal_RankDecomp_finrank_U0
-- name    : GroundTheory.Automorphic.GJGlobal.RankDecomp.finrank_U0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:25:43.921746+00:00
-- url     : https://prove2.me/theorems/9ce85bac-a44d-483a-afbf-40e523934109
-- title:
--   Rank Decomp: finrank U0
-- statement:
--   The Rank Decomp construction uses the finrank U0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldRank.lean#L26-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldRank.lean#L26-L47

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

theorem GroundTheory.Automorphic.GJGlobal.RankDecomp.finrank_U0 (hk : k ≤ n) : finrank K (U0 (K := K) (n := n) k) = k := by sorry
