-- Prove2me | Theorems.hex_d1.hex_07.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_M_le
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.sum_M_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:19:29.514678+00:00
-- url     : https://prove2.me/theorems/d1074237-625a-4c7d-a836-bc5f21ce6e8d
-- title:
--   Pf: sum M le
-- statement:
--   The Pf construction uses the sum M le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FrameZeroStrictMono.lean#L143-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FrameZeroStrictMono.lean#L143-L145

import Definitions.hex_f3.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumPosOfPer
import Definitions.hex_49.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrameZeroStrictMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}

theorem Formalism.MainNotions.SelectionLemmas.Pf.sum_M_le : ((r + K - 1 : ℕ) : ℝ) ≤ Dat.k (r := r) K := by sorry
