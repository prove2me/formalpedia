-- Prove2me | Theorems.hex_6a.hex_2a.Thm_Formalism_MainNotions_Pf14_frame_pairs
-- name    : Formalism.MainNotions.Pf14.frame_pairs
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:09:01.920981+00:00
-- url     : https://prove2.me/theorems/6a2a6ce2-b41b-5df1-b3d7-932802ae399e
-- title:
--   Pf14: frame pairs
-- statement:
--   The Pf14 construction uses the frame pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/SPbound.lean#L101-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/SPbound.lean#L101-L140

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
variable {n' r : ℕ} [NeZero n'] {F : Frames n' r} {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.Pf14.frame_pairs (hV : F.Valid L₁ N₁) (hr : 1 ≤ r) (t : Fin n') :
    (((Finset.range F.J) ×ˢ (Finset.univ : Finset (Fin r))).filter
      (fun x => t = posOf n' (F.fr (x.1 : ℤ) x.2.val))).card ≤ 1 := by sorry
