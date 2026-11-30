-- Prove2me | Theorems.hex_8a.hex_df.Thm_Formalism_MainNotions_SelectionLemmas_Pf_r_le_length
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.r_le_length
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:24:12.107051+00:00
-- url     : https://prove2.me/theorems/8adfa093-4cf2-5233-a0cf-7f6bf5ae99ac
-- title:
--   Pf: r le length
-- statement:
--   The Pf construction uses the r le length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/OldestLetterInSegment.lean#L43-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/OldestLetterInSegment.lean#L43-L76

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

theorem Formalism.MainNotions.SelectionLemmas.Pf.r_le_length {F : Frames n' r} {L₁ N₁ : ℕ} (hV : F.Valid L₁ N₁) (j x : ℤ) (hx : x ∈ F.letters j)
    (hW : ¬ F.IsW j x) : r ≤ (evL F j x).length := by sorry
