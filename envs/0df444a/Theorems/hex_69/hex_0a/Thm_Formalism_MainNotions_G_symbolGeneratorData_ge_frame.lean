-- Prove2me | Theorems.hex_69.hex_0a.Thm_Formalism_MainNotions_G_symbolGeneratorData_ge_frame
-- name    : Formalism.MainNotions.G.symbolGeneratorData.ge_frame
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:36:53.400072+00:00
-- url     : https://prove2.me/theorems/690a0e6a-53f8-503a-886c-96ca939d2a1b
-- title:
--   symbol Generator Data: ge frame
-- statement:
--   The symbol Generator Data construction uses the ge frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/GeOldest.lean#L107-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/GeOldest.lean#L107-L119

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_27.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeOldest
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
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r)

theorem Formalism.MainNotions.G.symbolGeneratorData.ge_frame (L₁ N₁ : ℕ) (hV : F.Valid L₁ N₁) (j t : ℤ) (ht : posOf n' t ∈ F.TT) (h0 : F.fr j 0 ≤ t) :
    ∀ i, i < r → t ≤ F.fr j i → ∃ i' ≤ i, t = F.fr j i' := by sorry
