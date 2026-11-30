-- Prove2me | Theorems.hex_d4.hex_0a.Thm_Formalism_MainNotions_Inhab_ord_nsmul_A
-- name    : Formalism.MainNotions.Inhab.ord_nsmul_A
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:03:52.941761+00:00
-- url     : https://prove2.me/theorems/d40a8baa-6684-527b-9bac-101f1cba9f72
-- title:
--   Inhab: ord nsmul A
-- statement:
--   The Inhab construction uses the ord nsmul A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/VVEqEmptyOfNotIsResidueClassZero.lean#L286-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/VVEqEmptyOfNotIsResidueClassZero.lean#L286-L287

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions NumberField IsDedekindDomain
variable {φ : Formalism.HC.Frame}

theorem Formalism.MainNotions.Inhab.ord_nsmul_A (h : φ.A) : φ.ord • h = 0 := by sorry
