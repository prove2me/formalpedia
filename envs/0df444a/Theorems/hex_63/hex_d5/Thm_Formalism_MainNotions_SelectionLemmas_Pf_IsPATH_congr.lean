-- Prove2me | Theorems.hex_63.hex_d5.Thm_Formalism_MainNotions_SelectionLemmas_Pf_IsPATH_congr
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.IsPATH_congr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:41:58.961558+00:00
-- url     : https://prove2.me/theorems/63d5d8e4-86b5-5b83-848c-e7660ed7b011
-- title:
--   Pf: Is PATH congr
-- statement:
--   The Pf construction uses the Is PATH congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TauDegreeOnPathBound.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TauDegreeOnPathBound.lean#L41-L45

import Definitions.hex_9a.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumSingleApplyZero
import Definitions.hex_59.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_OldestLetterInSegment
import Definitions.hex_a1.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TauDegreeOnPathBound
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
variable {n' r : ℕ} [NeZero n'] [NeZero r] (X : Dat n' r) (p K : ℕ) [NeZero K]

theorem Formalism.MainNotions.SelectionLemmas.Pf.IsPATH_congr (j : ℤ) {b b' : ℤ → ℕ} (h : ∀ x, x < X.F.fr j 0 → b x = b' x)
    {μ : Fin (segN X.F j + 1) → Fin (r + K) → ℤ} {dd : Fin (segN X.F j) → ℕ} (hP : X.IsPATH p K j b μ dd) :
    X.IsPATH p K j b' μ dd := by sorry
