-- Prove2me | Theorems.hex_73.hex_05.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_sum_shift_le
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.T.sum_shift_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:42:21.985821+00:00
-- url     : https://prove2.me/theorems/73055c41-bfa0-53aa-998c-ac5f93d70d5b
-- title:
--   T: sum shift le
-- statement:
--   The T construction uses the sum shift le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TypicalPathOrdersSmall.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TypicalPathOrdersSmall.lean#L9-L20

import Definitions.hex_29.hex_6f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NegDminusLeMu
import Definitions.hex_98.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TypicalPathOrdersSmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.T
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas

theorem Formalism.MainNotions.SelectionLemmas.Pf.T.sum_shift_le : ∀ (K : ℕ) [NeZero K] (f g : Fin K → ℤ), (∀ c, 0 ≤ g c) →
    (∀ (c : Fin K) (h : c.val + 1 < K), f ⟨c.val + 1, h⟩ ≤ g c) → ∑ c, f c ≤ f 0 + ∑ c, g c := by sorry
