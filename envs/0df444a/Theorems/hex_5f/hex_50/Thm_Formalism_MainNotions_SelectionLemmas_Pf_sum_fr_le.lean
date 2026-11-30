-- Prove2me | Theorems.hex_5f.hex_50.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_fr_le
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.sum_fr_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:14:24.752986+00:00
-- url     : https://prove2.me/theorems/5f5082bf-972a-4b33-8fcb-e69fe453a4b1
-- title:
--   Pf: sum fr le
-- statement:
--   The Pf construction uses the sum fr le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SumPosOfPer.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SumPosOfPer.lean#L39-L44

import Definitions.hex_78.hex_13.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumTotalLoss
import Definitions.hex_b0.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TopDegreeComparison
import Definitions.hex_f3.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumPosOfPer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {n' r : ℕ} [NeZero n'] [NeZero r] {F : Frames n' r} {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.sum_fr_le (hV : F.Valid L₁ N₁) (j : ℤ) (i i' : ℕ) (h : i ≤ i') (h' : i' < r) :
    F.fr j i ≤ F.fr j i' := by sorry
