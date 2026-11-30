-- Prove2me | Theorems.hex_d6.hex_80.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_W_frame
-- name    : Formalism.MainNotions.G.symbolGeneratorData.dv_W_frame
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:57:17.101169+00:00
-- url     : https://prove2.me/theorems/d68035cc-f803-5bb0-b251-bb6c242d1aca
-- title:
--   symbol Generator Data: dv W frame
-- statement:
--   The symbol Generator Data construction uses the dv W frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L336-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L336-L350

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

theorem Formalism.MainNotions.G.symbolGeneratorData.dv_W_frame (hV : F.Valid L₁ N₁) (hr : 1 ≤ r) (j y : ℤ) (hy : y ∈ F.letters j) (hW : y ≤ F.fr (j - 1) (r - 1)) :
    ∃ l < r, y = F.fr (j - 1) l := by sorry
