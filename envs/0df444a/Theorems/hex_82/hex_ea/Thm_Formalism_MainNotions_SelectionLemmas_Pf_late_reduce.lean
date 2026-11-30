-- Prove2me | Theorems.hex_82.hex_ea.Thm_Formalism_MainNotions_SelectionLemmas_Pf_late_reduce
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.late_reduce
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:52:46.485112+00:00
-- url     : https://prove2.me/theorems/82eaaf4a-2496-5d77-8d63-71543cefd318
-- title:
--   Pf: late reduce
-- statement:
--   The Pf construction uses the late reduce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/CoarseLabelFactorisation.lean#L32-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/CoarseLabelFactorisation.lean#L32-L69

import Definitions.hex_b0.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TopDegreeComparison
import Definitions.hex_43.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CoarseLabelFactorisation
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

theorem Formalism.MainNotions.SelectionLemmas.Pf.late_reduce (hV : F.Valid L₁ N₁) (j x : ℤ) (hx : x ∈ F.letters j) (hW : ¬ F.IsW j x) :
    ∃ j' : ℕ, j' < F.J ∧ ∃ x' : ℤ, x' ∈ F.letters (j' : ℤ) ∧ ¬ F.IsW (j' : ℤ) x' ∧ posOf n' x' = posOf n' x ∧
      F.dist (j' : ℤ) x' = F.dist j x := by sorry
