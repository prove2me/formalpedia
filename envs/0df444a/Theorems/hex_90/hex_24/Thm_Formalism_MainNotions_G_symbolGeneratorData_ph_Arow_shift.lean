-- Prove2me | Theorems.hex_90.hex_24.Thm_Formalism_MainNotions_G_symbolGeneratorData_ph_Arow_shift
-- name    : Formalism.MainNotions.G.symbolGeneratorData.ph_Arow_shift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:56:07.952133+00:00
-- url     : https://prove2.me/theorems/9024f729-69c8-5937-94b5-bcec42928d0c
-- title:
--   symbol Generator Data: ph Arow shift
-- statement:
--   The symbol Generator Data construction uses the ph Arow shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/PhProdShift.lean#L38-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/PhProdShift.lean#L38-L53

import Definitions.hex_27.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeOldest
import Definitions.hex_1a.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LeadingDepthOneMemClosure
import Definitions.hex_41.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_PhProdShift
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.G.symbolGeneratorData.ph_Arow_shift (hV : F.Valid L₁ N₁) (hn : Even n') (hr : 1 ≤ r) (x t : ℤ) (l : ℕ) (hl : l < r) :
    Arow F (x + n' * t) l = Arow F x l + n' * t := by sorry
