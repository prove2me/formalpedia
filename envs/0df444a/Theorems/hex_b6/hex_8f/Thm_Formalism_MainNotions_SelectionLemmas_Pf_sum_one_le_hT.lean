-- Prove2me | Theorems.hex_b6.hex_8f.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_one_le_hT
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.sum_one_le_hT
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:24:39.986272+00:00
-- url     : https://prove2.me/theorems/b68f0f10-f734-4e0e-8bda-877bf690caa5
-- title:
--   Pf: sum one le h T
-- statement:
--   The Pf construction uses the sum one le h T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SumMemLaSet.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SumMemLaSet.lean#L13-L18

import Definitions.hex_5a.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FamilyDegreesAdmissible
import Definitions.hex_48.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumMemLaSet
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
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {n' r : ℕ} [NeZero n'] {X : Dat n' r} {p K : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.sum_one_le_hT (t : Fin n') (v : Fin (r + K) → ℕ) : 1 ≤ X.sumhT p K t v := by sorry
