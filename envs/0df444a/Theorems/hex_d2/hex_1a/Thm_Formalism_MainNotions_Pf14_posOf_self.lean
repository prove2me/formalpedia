-- Prove2me | Theorems.hex_d2.hex_1a.Thm_Formalism_MainNotions_Pf14_posOf_self
-- name    : Formalism.MainNotions.Pf14.posOf_self
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:06:53.733236+00:00
-- url     : https://prove2.me/theorems/d21a0806-094c-5aff-a60d-d4f7d7575a6a
-- title:
--   Pf14: pos Of self
-- statement:
--   The Pf14 construction uses the pos Of self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/SPbound.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/SPbound.lean#L38-L43

import Definitions.hex_7a.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SPtrueHom
import Definitions.hex_4a.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_GainBoundAt
import Definitions.hex_63.hex_58.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SPbound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' : ℕ} [NeZero n']

theorem Formalism.MainNotions.Pf14.posOf_self (s : Fin n') : posOf n' (s.val : ℤ) = s := by sorry
