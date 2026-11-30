-- Prove2me | Theorems.hex_d1.hex_b2.Thm_Formalism_MainNotions_SizesAt_eleven_le
-- name    : Formalism.MainNotions.SizesAt.eleven_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:54:59.292272+00:00
-- url     : https://prove2.me/theorems/d1b296c2-782b-56e4-b9a4-5d829264493f
-- title:
--   Sizes At: eleven le
-- statement:
--   The Sizes At construction uses the eleven le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ElevenLe.lean#L140-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ElevenLe.lean#L140-L141

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions
variable {D : D7} (L : SizeData₂ D)

theorem Formalism.MainNotions.SizesAt.eleven_le {D : D7} {L : SizeData₂ D} (S : SizesAt L) : 11 ≤ D.host.splitBound := by sorry
