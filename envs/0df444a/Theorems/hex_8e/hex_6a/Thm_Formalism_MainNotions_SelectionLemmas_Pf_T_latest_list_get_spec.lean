-- Prove2me | Theorems.hex_8e.hex_6a.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_latest_list_get_spec
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.T.latest_list_get_spec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:59:12.315667+00:00
-- url     : https://prove2.me/theorems/8e6a16dc-26f8-583b-94ef-f080e99a7362
-- title:
--   T: latest list get spec
-- statement:
--   The T construction uses the latest list get spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/CountFromEqFilterLength.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/CountFromEqFilterLength.lean#L66-L71

import Definitions.hex_ab.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DplusLeBeA
import Definitions.hex_98.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TypicalPathOrdersSmall
import Definitions.hex_93.hex_5e.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_FinalT
import Definitions.hex_9a.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CountFromEqFilterLength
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
open Formalism.InvariantFactorPaths

theorem Formalism.MainNotions.SelectionLemmas.Pf.T.latest_list_get_spec (P : ℕ → Bool) (M e : ℕ) (he : e < (latestList P M).length) :
    ((1 ≤ (latestList P M)[e] ∧ (latestList P M)[e] ≤ M) ∧ P (latestList P M)[e] = true) ∧
      countFrom P M (latestList P M)[e] = e + 1 := by sorry
