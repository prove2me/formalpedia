-- Prove2me | Theorems.hex_c2.hex_21.Thm_Formalism_MainNotions_flipOneThree_Pf_restRSIso_of
-- name    : Formalism.MainNotions.flipOneThree.Pf.restRSIso_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:08:31.724635+00:00
-- url     : https://prove2.me/theorems/c22106dc-1b7a-5428-b005-918323b03fe1
-- title:
--   Pf: rest RSIso of
-- statement:
--   The Pf construction uses the rest RSIso of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LpRingIndepOf.lean#L13-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LpRingIndepOf.lean#L13-L49

import Definitions.hex_7d.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_HLepolyTr
import Definitions.hex_3e.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LpRingIndepOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.restRSIso_of (hW : WittIdent) (hO : RestOIso) : RestRSIso := by sorry
