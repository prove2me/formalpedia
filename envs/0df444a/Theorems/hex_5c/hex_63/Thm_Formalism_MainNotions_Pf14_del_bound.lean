-- Prove2me | Theorems.hex_5c.hex_63.Thm_Formalism_MainNotions_Pf14_del_bound
-- name    : Formalism.MainNotions.Pf14.del_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:38:38.041639+00:00
-- url     : https://prove2.me/theorems/5c63db24-d593-5a30-af7d-5e80cd909837
-- title:
--   Pf14: del bound
-- statement:
--   The Pf14 construction uses the del bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EDelApply.lean#L27-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EDelApply.lean#L27-L141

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

theorem Formalism.MainNotions.Pf14.del_bound (hF : FramesOK TT L₁ L₂ N₁ G' F) (hr : 1 ≤ r) (hG : G' ≤ n') (k c' : ℕ) (t : Fin n') :
    ∑ j ∈ Finset.range F.J, (c' * alpha p F k (j : ℤ) + c') * eDel p n' F (j : ℤ) t ≤
      (c' * (1 + r * k * p ^ G') + c') * p ^ G' := by sorry
