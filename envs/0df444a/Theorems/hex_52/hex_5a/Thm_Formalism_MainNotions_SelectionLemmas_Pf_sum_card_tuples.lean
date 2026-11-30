-- Prove2me | Theorems.hex_52.hex_5a.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_card_tuples
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.sum_card_tuples
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:45:30.393756+00:00
-- url     : https://prove2.me/theorems/525a9f2c-3eb6-5e13-b68a-7029751d71ff
-- title:
--   Pf: sum card tuples
-- statement:
--   The Pf construction uses the sum card tuples property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FactorialMulChooseEqProdRange.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FactorialMulChooseEqProdRange.lean#L9-L19

import Definitions.hex_56.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_RestCountOf
import Definitions.hex_ce.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FactorialMulChooseEqProdRange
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
open Finset

theorem Formalism.MainNotions.SelectionLemmas.Pf.sum_card_tuples (k n : ℕ) (hk : 0 < k) :
    (Finset.piAntidiag (Finset.univ : Finset (Fin k)) n).card = (n + k - 1).choose (k - 1) := by sorry
