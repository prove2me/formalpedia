-- Prove2me | Theorems.hex_c2.hex_89.Thm_GroundTheory_Automorphic_GJGlobal_rank_eq_iff_isUnit_det
-- name    : GroundTheory.Automorphic.GJGlobal.rank_eq_iff_isUnit_det
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:13:31.143467+00:00
-- url     : https://prove2.me/theorems/c2897080-66e2-4954-a9a6-7f3151a7ede0
-- title:
--   GJGlobal: rank eq iff is Unit det
-- statement:
--   The GJGlobal construction uses the rank eq iff is Unit det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalRank.lean#L11-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalRank.lean#L11-L23

import Mathlib
import Definitions.hex_d1.hex_c2.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GJGlobal
variable {K : Type*} [Field K] {n : ℕ}

theorem GroundTheory.Automorphic.GJGlobal.rank_eq_iff_isUnit_det (ξ : Matrix (Fin n) (Fin n) K) : ξ.rank = n ↔ IsUnit ξ.det := by sorry
