-- Prove2me | Theorems.hex_a0.hex_6b.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sg_mul_le
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.sg_mul_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:45:58.887349+00:00
-- url     : https://prove2.me/theorems/a06b4392-433b-58c6-b527-b5c76ea2f477
-- title:
--   Pf: sg mul le
-- statement:
--   The Pf construction uses the sg mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TopCountLowerBoundsOfOccurrence.lean#L33-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TopCountLowerBoundsOfOccurrence.lean#L33-L74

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

theorem Formalism.MainNotions.SelectionLemmas.Pf.sg_mul_le (hX : X.Hyp p K) (j x : ℤ) (hx : x ∈ X.toLate j) (i : Fin r) :
    (X.sg p K j x : ℝ) * (p : ℝ) ^ X.F.dist j (X.row j x i) ≤ 2 * X.a / (Dat.k (r := r) K ^ 2 * X.Y) := by sorry
