-- Prove2me | Theorems.hex_52.hex_41.Thm_Formalism_L2_SG_Pf_RowRegroup_inner_toLp_single_same
-- name    : Formalism.L2.SG.Pf.RowRegroup.inner_toLp_single_same
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:42:54.851787+00:00
-- url     : https://prove2.me/theorems/5241d78b-cb1b-5e5c-b5f7-3112d2470d0a
-- title:
--   Row Regroup: inner to Lp single same
-- statement:
--   The Row Regroup construction uses the inner to Lp single same property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/Regroup.lean#L79-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/Regroup.lean#L79-L87

import Mathlib
import Definitions.hex_d0.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence
import Definitions.hex_0d.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_Regroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowRegroup

theorem Formalism.L2.SG.Pf.RowRegroup.inner_toLp_single_same {K F : Type*} [Fintype K] [DecidableEq K] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (k : K) (x y : F) :
    inner ℂ (WithLp.toLp 2 (Pi.single k x : K → F)) (WithLp.toLp 2 (Pi.single k y : K → F)) = inner ℂ x y := by sorry
