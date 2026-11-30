-- Prove2me | Theorems.hex_d2.hex_a7.Thm_GroundTheory_Automorphic_GJGlobal_RankDecomp_mem_R_iff
-- name    : GroundTheory.Automorphic.GJGlobal.RankDecomp.mem_R_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:43:13.911902+00:00
-- url     : https://prove2.me/theorems/d2a7e2d6-d28e-4690-b96d-020ae6bc3834
-- title:
--   Rank Decomp: mem R iff
-- statement:
--   The Rank Decomp construction uses the mem R iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldRank.lean#L131-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldRank.lean#L131-L141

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

theorem GroundTheory.Automorphic.GJGlobal.RankDecomp.mem_R_iff (hk : k ≤ n) {Z : Matrix (Fin n) (Fin n) K} : Z ∈ R k ↔ kerM Z = U0 k := by sorry
