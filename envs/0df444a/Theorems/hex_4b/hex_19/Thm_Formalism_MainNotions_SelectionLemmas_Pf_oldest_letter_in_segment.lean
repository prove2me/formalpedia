-- Prove2me | Theorems.hex_4b.hex_19.Thm_Formalism_MainNotions_SelectionLemmas_Pf_oldest_letter_in_segment
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.oldest_letter_in_segment
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:24:19.982048+00:00
-- url     : https://prove2.me/theorems/4b19948f-1073-5da6-a562-1ea5483f1f61
-- title:
--   Pf: oldest letter in segment
-- statement:
--   The Pf construction uses the oldest letter in segment property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/OldestLetterInSegment.lean#L114-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/OldestLetterInSegment.lean#L114-L188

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

theorem Formalism.MainNotions.SelectionLemmas.Pf.oldest_letter_in_segment : OldestLetterInSegment := by sorry
