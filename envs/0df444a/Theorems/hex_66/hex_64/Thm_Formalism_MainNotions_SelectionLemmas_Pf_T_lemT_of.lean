-- Prove2me | Theorems.hex_66.hex_64.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_lemT_of
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.T.lemT_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:45:00.049042+00:00
-- url     : https://prove2.me/theorems/6664ebe4-6b61-5816-beff-e9099cb00059
-- title:
--   T: lem T of
-- statement:
--   The T construction uses the lem T of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/AtypicalPathSmallWeight.lean#L112-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/AtypicalPathSmallWeight.lean#L112-L203

import Definitions.hex_e5.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_GoodPathWeight
import Definitions.hex_bb.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_AtypicalPathSmallWeight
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
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.T
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {N r K : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.T.lemT_of (ha : PathWeightEqRank) (hb : PathCountFinite) (hc : AtypicalPathSmallWeight) (hd : TypicalPathOrdersSmall) : LemT := by sorry
