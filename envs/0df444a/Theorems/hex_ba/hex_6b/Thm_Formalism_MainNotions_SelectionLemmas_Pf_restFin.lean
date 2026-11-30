-- Prove2me | Theorems.hex_ba.hex_6b.Thm_Formalism_MainNotions_SelectionLemmas_Pf_restFin
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.restFin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:59:34.767185+00:00
-- url     : https://prove2.me/theorems/ba6bc6fb-6f55-5c2c-8f35-23b91856e5e4
-- title:
--   Pf: rest Fin
-- statement:
--   The Pf construction uses the rest Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FiniteRestrictSupport.lean#L52-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FiniteRestrictSupport.lean#L52-L61

import Definitions.hex_e5.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_GoodPathWeight
import Definitions.hex_2e.hex_45.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FiniteRestrictSupport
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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas

theorem Formalism.MainNotions.SelectionLemmas.Pf.restFin : RestFin := by sorry
