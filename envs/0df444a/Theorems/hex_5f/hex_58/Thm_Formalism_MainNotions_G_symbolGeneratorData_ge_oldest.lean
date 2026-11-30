-- Prove2me | Theorems.hex_5f.hex_58.Thm_Formalism_MainNotions_G_symbolGeneratorData_ge_oldest
-- name    : Formalism.MainNotions.G.symbolGeneratorData.ge_oldest
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T09:24:54.826128+00:00
-- url     : https://prove2.me/theorems/5f58a533-4c39-4ee8-9c84-9daa0d9b2629
-- title:
--   symbol Generator Data: ge oldest
-- statement:
--   The symbol Generator Data construction uses the ge oldest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/GeOldest.lean#L82-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/GeOldest.lean#L82-L105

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

theorem Formalism.MainNotions.G.symbolGeneratorData.ge_oldest (L₁ N₁ : ℕ) (hV : F.Valid L₁ N₁) (hr : 1 ≤ r) (j x : ℤ) (hx : x ∈ F.letters j)
    (hW : ¬ F.IsW j x) :
    (F.oldest j x ∈ F.letters j ∧ Even (F.oldest j x) ∧ F.oldest j x < x) ∧ geN F x (F.oldest j x) = r - 1 := by sorry
