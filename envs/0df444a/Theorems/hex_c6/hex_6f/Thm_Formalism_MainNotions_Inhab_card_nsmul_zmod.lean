-- Prove2me | Theorems.hex_c6.hex_6f.Thm_Formalism_MainNotions_Inhab_card_nsmul_zmod
-- name    : Formalism.MainNotions.Inhab.card_nsmul_zmod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:00:10.612656+00:00
-- url     : https://prove2.me/theorems/c66fd25d-6525-5c90-aea7-58d41f26fedd
-- title:
--   Inhab: card nsmul zmod
-- statement:
--   The Inhab construction uses the card nsmul zmod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/VVEqEmptyOfNotIsResidueClassZero.lean#L138-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/VVEqEmptyOfNotIsResidueClassZero.lean#L138-L139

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
variable {N : ℕ} [NeZero N]

theorem Formalism.MainNotions.Inhab.card_nsmul_zmod (h : ZMod N) : N • h = 0 := by sorry
