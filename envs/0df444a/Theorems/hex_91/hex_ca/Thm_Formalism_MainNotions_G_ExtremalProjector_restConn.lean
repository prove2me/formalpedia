-- Prove2me | Theorems.hex_91.hex_ca.Thm_Formalism_MainNotions_G_ExtremalProjector_restConn
-- name    : Formalism.MainNotions.G.ExtremalProjector.restConn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:38:07.922241+00:00
-- url     : https://prove2.me/theorems/91ca7583-12f5-494e-924a-428333eacbb0
-- title:
--   Extremal Projector: rest Conn
-- statement:
--   The Extremal Projector construction uses the rest Conn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/CnNODrop.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/CnNODrop.lean#L84-L88

import Definitions.hex_01.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_IdxOfAppendSecond
import Definitions.hex_92.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnNODrop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G
variable {n : ℕ}

theorem Formalism.MainNotions.G.ExtremalProjector.restConn : RestConn := by sorry
