-- Prove2me | Theorems.hex_60.hex_54.Thm_Formalism_MainNotions_SelectionLemmas_Pf_restSel
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.restSel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:45:02.507011+00:00
-- url     : https://prove2.me/theorems/6054ef07-0b3b-58d6-9d6c-122357e052b5
-- title:
--   Pf: rest Sel
-- statement:
--   The Pf construction uses the rest Sel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SelIsComplRestrictSupport.lean#L106-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SelIsComplRestrictSupport.lean#L106-L144

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_73.hex_08.Def_Lemmata_ComplementLifts_ComplLift
import Definitions.hex_91.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SelIsComplRestrictSupport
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
open Formalism.MainNotions.G

theorem Formalism.MainNotions.SelectionLemmas.Pf.restSel : RestSel := by sorry
