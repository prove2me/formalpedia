-- Prove2me | Theorems.hex_c5.hex_8a.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_final_num
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.TE.final_num
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:42:40.791196+00:00
-- url     : https://prove2.me/theorems/c58a01a6-52d8-542f-95cd-ae66e8b27e30
-- title:
--   TE: final num
-- statement:
--   The TE construction uses the final num property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DistAddTwoLeOfSameVec.lean#L84-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DistAddTwoLeOfSameVec.lean#L84-L127

import Definitions.hex_63.hex_e0.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FourHundredSixteenLeA
import Definitions.hex_98.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TypicalPathOrdersSmall
import Definitions.hex_64.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DistAddTwoLeOfSameVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.TE
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace Formalism.MainNotions.SelectionLemmas.Pf.T
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}

theorem Formalism.MainNotions.SelectionLemmas.Pf.TE.final_num (hX : X.Hyp p K) (hLa : 1088 ≤ X.CLa) (hk : 1088 ≤ X.Ck) (N : ℕ) (hN : N ≤ X.Ns) :
    Real.exp (11 * (N : ℝ) ^ 2 * ell0 N X.a - min X.La ((r + K : ℕ) : ℝ) / 32) ≤ 1 / X.a ^ (X.Ns ^ 2) := by sorry
