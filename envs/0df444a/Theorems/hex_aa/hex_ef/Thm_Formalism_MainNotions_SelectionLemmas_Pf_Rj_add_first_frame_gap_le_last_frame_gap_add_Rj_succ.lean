-- Prove2me | Theorems.hex_aa.hex_ef.Thm_Formalism_MainNotions_SelectionLemmas_Pf_Rj_add_first_frame_gap_le_last_frame_gap_add_Rj_succ
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.Rj_add_first_frame_gap_le_last_frame_gap_add_Rj_succ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:17:19.446371+00:00
-- url     : https://prove2.me/theorems/aaef5f57-8998-5ce6-897b-5ee1c0136fc3
-- title:
--   Pf: Rj add first frame gap le last frame gap add Rj succ
-- statement:
--   The Pf construction uses the Rj add first frame gap le last frame gap add Rj succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FrameZeroStrictMono.lean#L13-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FrameZeroStrictMono.lean#L13-L45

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

theorem Formalism.MainNotions.SelectionLemmas.Pf.Rj_add_first_frame_gap_le_last_frame_gap_add_Rj_succ (hX : X.Hyp p K) (j : ℤ) :
    (X.Rj p K j : ℤ) + (X.F.fr j 0 - X.F.fr (j - 1) 0) ≤
      X.F.fr (j + 1) (r - 1) - X.F.fr j (r - 1) + X.Rj p K (j + 1) := by sorry
