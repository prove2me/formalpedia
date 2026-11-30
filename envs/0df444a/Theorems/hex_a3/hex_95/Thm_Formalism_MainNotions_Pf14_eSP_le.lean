-- Prove2me | Theorems.hex_a3.hex_95.Thm_Formalism_MainNotions_Pf14_eSP_le
-- name    : Formalism.MainNotions.Pf14.eSP_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:41:12.323902+00:00
-- url     : https://prove2.me/theorems/a395cfb5-8c2e-5c46-afde-4a14bf7df9ef
-- title:
--   Pf14: e SP le
-- statement:
--   The Pf14 construction uses the e SP le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EDelApply.lean#L371-L384
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EDelApply.lean#L371-L384

import Definitions.hex_63.hex_58.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SPbound
import Definitions.hex_7b.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EDelApply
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
variable (p n' : ℕ) [Fact p.Prime] [NeZero n'] {r : ℕ} (F : Frames n' r)
variable {p n' F} {TT : Finset (Fin n')} {L₁ L₂ N₁ G' : ℕ}

theorem Formalism.MainNotions.Pf14.eSP_le (hF : FramesOK TT L₁ L₂ N₁ G' F) (hr : 1 ≤ r) (hG : G' ≤ n')
    (hI : Formalism.G0.CondIntervals n' (F.TT.map Fin.valEmbedding) G' N₁) (k c' : ℕ) (t : Fin n') :
    eSP p n' F k c' (p ^ G') t ≤ (c' * (1 + r * k * p ^ G') + c') * p ^ G' +
      (N₁ + 1) * (((2 * p ^ G' + 3) * c' + k * p ^ G') * (r * p ^ G')) := by sorry
