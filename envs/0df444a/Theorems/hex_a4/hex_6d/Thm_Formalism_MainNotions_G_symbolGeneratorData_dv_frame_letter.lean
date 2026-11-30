-- Prove2me | Theorems.hex_a4.hex_6d.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_frame_letter
-- name    : Formalism.MainNotions.G.symbolGeneratorData.dv_frame_letter
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:57:17.073727+00:00
-- url     : https://prove2.me/theorems/a46d19ed-300d-502b-9d61-a526ae104e9a
-- title:
--   symbol Generator Data: dv frame letter
-- statement:
--   The symbol Generator Data construction uses the dv frame letter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L320-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L320-L327

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r)
variable {F} {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.G.symbolGeneratorData.dv_frame_letter (hV : F.Valid L₁ N₁) (hr : 1 ≤ r) (j : ℤ) (l : ℕ) (hl : l < r) :
    F.fr (j - 1) l ∈ F.letters j := by sorry
