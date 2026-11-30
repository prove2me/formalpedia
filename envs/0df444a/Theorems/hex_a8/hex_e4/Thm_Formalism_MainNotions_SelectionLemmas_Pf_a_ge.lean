-- Prove2me | Theorems.hex_a8.hex_e4.Thm_Formalism_MainNotions_SelectionLemmas_Pf_a_ge
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.a_ge
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:59:23.654698+00:00
-- url     : https://prove2.me/theorems/a8e4386b-dccb-59b1-be94-d413414957a7
-- title:
--   Pf: a ge
-- statement:
--   The Pf construction uses the a ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TopCountLowerBoundsOfOccurrence.lean#L177-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TopCountLowerBoundsOfOccurrence.lean#L177-L196

import Definitions.hex_59.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_OldestLetterInSegment
import Definitions.hex_c1.hex_2f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TopCountLowerBoundsOfOccurrence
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
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}

theorem Formalism.MainNotions.SelectionLemmas.Pf.a_ge (hX : X.Hyp p K) : 32 * ((X.E₀ : ℝ) + X.mStar + 1) ≤ X.a := by sorry
