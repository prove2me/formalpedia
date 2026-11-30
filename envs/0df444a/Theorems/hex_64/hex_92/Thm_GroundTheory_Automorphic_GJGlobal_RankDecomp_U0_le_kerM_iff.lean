-- Prove2me | Theorems.hex_64.hex_92.Thm_GroundTheory_Automorphic_GJGlobal_RankDecomp_U0_le_kerM_iff
-- name    : GroundTheory.Automorphic.GJGlobal.RankDecomp.U0_le_kerM_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:42:52.581294+00:00
-- url     : https://prove2.me/theorems/64924f94-08df-4d10-95c1-e509f85d2868
-- title:
--   Rank Decomp: U0 le ker M iff
-- statement:
--   The Rank Decomp construction uses the U0 le ker M iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldRank.lean#L109-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldRank.lean#L109-L124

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

theorem GroundTheory.Automorphic.GJGlobal.RankDecomp.U0_le_kerM_iff {Z : Matrix (Fin n) (Fin n) K} :
    U0 k ≤ kerM Z ↔ ∀ i j : Fin n, (j : ℕ) < k → Z i j = 0 := by sorry
