-- Prove2me | Theorems.hex_c4.hex_1f.Thm_Formalism_MainNotions_Pf14_manyEdges
-- name    : Formalism.MainNotions.Pf14.manyEdges
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:35:31.846756+00:00
-- url     : https://prove2.me/theorems/c41f4b0f-7d4b-5725-b350-b874306b848a
-- title:
--   Pf14: many Edges
-- statement:
--   The Pf14 construction uses the many Edges property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/ColSpanMap.lean#L166-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/ColSpanMap.lean#L166-L211

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_6b.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ColSpanMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G

theorem Formalism.MainNotions.Pf14.manyEdges : ManyEdges := by sorry
