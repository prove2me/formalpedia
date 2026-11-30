-- Prove2me | Theorems.hex_98.hex_41.Thm_Formalism_MainNotions_SelectionLemmas_Pf_frame_zero_strict_mono
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.frame_zero_strict_mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:15:20.655532+00:00
-- url     : https://prove2.me/theorems/9841652b-e98d-5873-bff1-e96cea821914
-- title:
--   Pf: frame zero strict mono
-- statement:
--   The Pf construction uses the frame zero strict mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FrameZeroStrictMono.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FrameZeroStrictMono.lean#L47-L50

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

theorem Formalism.MainNotions.SelectionLemmas.Pf.frame_zero_strict_mono (hX : X.Hyp p K) (j : ℤ) : X.F.fr (j - 1) 0 < X.F.fr j 0 := by sorry
