-- Prove2me | Theorems.hex_6b.hex_d0.Thm_Formalism_MainNotions_SelectionLemmas_Pf_late_row_injective
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.late_row_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:47:33.770138+00:00
-- url     : https://prove2.me/theorems/6bd06313-4988-5702-852a-36959e47688c
-- title:
--   Pf: late row injective
-- statement:
--   The Pf construction uses the late row injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/OldestLetterInSegment.lean#L93-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/OldestLetterInSegment.lean#L93-L112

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

theorem Formalism.MainNotions.SelectionLemmas.Pf.late_row_injective : LateIndexInjective := by sorry
