-- Prove2me | Theorems.hex_6e.hex_1a.Thm_Formalism_MainNotions_Inhab_bsC_orb
-- name    : Formalism.MainNotions.Inhab.bsC_orb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:00:07.520139+00:00
-- url     : https://prove2.me/theorems/6e1a8209-aeec-5c12-823b-7c6d430f1f98
-- title:
--   Inhab: bs C orb
-- statement:
--   The Inhab construction uses the bs C orb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/VVEqEmptyOfNotIsResidueClassZero.lean#L141-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/VVEqEmptyOfNotIsResidueClassZero.lean#L141-L147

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

theorem Formalism.MainNotions.Inhab.bsC_orb (h t : ZMod N) : ∃ i : ℕ, bsC h t + i • h = t := by sorry
