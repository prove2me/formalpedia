-- Prove2me | Theorems.hex_5c.hex_7d.Thm_Formalism_MainNotions_SelectionLemmas_Pf_LL_unique
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.LL_unique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:41:38.430244+00:00
-- url     : https://prove2.me/theorems/5c7d9162-eef8-5f79-ae67-1812de09d7f7
-- title:
--   Pf: LL unique
-- statement:
--   The Pf construction uses the LL unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TopDegreeComparison.lean#L27-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TopDegreeComparison.lean#L27-L104

import Definitions.hex_3f.hex_2c.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscriminantMultihomogeneous
import Definitions.hex_66.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TopOccursInAtMostTwoSegments
import Definitions.hex_b0.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TopDegreeComparison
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
variable {n' r : ℕ} [NeZero n'] [NeZero r] {F : Frames n' r} {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.LL_unique (hV : F.Valid L₁ N₁) (j0 : ℕ) (hj0 : j0 < F.J) (z : ℤ) (hz : z ∈ F.LLset (j0 : ℤ))
    (j : ℕ) (hj : j < F.J) (x : ℤ) (hx : x ∈ F.letters (j : ℤ)) (hxz : posOf n' x = posOf n' z) :
    j = j0 ∧ x = z := by sorry
