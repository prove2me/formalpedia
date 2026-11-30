-- Prove2me | Theorems.hex_98.hex_30.Thm_Formalism_MainNotions_SelectionLemmas_Pf_top_occurs_in_at_most_two_segments
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.top_occurs_in_at_most_two_segments
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:50:29.864818+00:00
-- url     : https://prove2.me/theorems/98301f6f-1ab9-52e3-86cf-dd16784e4b21
-- title:
--   Pf: top occurs in at most two segments
-- statement:
--   The Pf construction uses the top occurs in at most two segments property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TopOccursInAtMostTwoSegments.lean#L37-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TopOccursInAtMostTwoSegments.lean#L37-L64

import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
import Definitions.hex_c1.hex_2f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TopCountLowerBoundsOfOccurrence
import Definitions.hex_66.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TopOccursInAtMostTwoSegments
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

theorem Formalism.MainNotions.SelectionLemmas.Pf.top_occurs_in_at_most_two_segments : LeadingLetterInAtMostTwoSegments := by sorry
