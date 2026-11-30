-- Prove2me | Theorems.hex_91.hex_ab.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_single_le_prod
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.sum_single_le_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:46:35.283029+00:00
-- url     : https://prove2.me/theorems/91abc33b-5357-5c65-bd7a-6f662d7ed47c
-- title:
--   Pf: sum single le prod
-- statement:
--   The Pf construction uses the sum single le prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FamilyDegreesAdmissible.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FamilyDegreesAdmissible.lean#L19-L25

import Definitions.hex_ce.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FactorialMulChooseEqProdRange
import Definitions.hex_5a.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FamilyDegreesAdmissible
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

theorem Formalism.MainNotions.SelectionLemmas.Pf.sum_single_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h1 : ∀ i ∈ s, 1 ≤ f i) {a : ι} (ha : a ∈ s) :
    f a ≤ ∏ i ∈ s, f i := by sorry
