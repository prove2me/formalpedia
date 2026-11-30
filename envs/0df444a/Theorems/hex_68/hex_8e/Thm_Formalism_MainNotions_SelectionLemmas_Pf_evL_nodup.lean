-- Prove2me | Theorems.hex_68.hex_8e.Thm_Formalism_MainNotions_SelectionLemmas_Pf_evL_nodup
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.evL_nodup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:24:17.173589+00:00
-- url     : https://prove2.me/theorems/688e4ddd-dae0-5c78-b4f3-075bfbfe23b2
-- title:
--   Pf: ev L nodup
-- statement:
--   The Pf construction uses the ev L nodup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/OldestLetterInSegment.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/OldestLetterInSegment.lean#L78-L81

import Definitions.hex_6b.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ThresholdPowerBoundOfCounts
import Definitions.hex_59.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_OldestLetterInSegment
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {n' r : ℕ} [NeZero n'] [NeZero r]

theorem Formalism.MainNotions.SelectionLemmas.Pf.evL_nodup (F : Frames n' r) (j x : ℤ) : (evL F j x).Nodup := by sorry
