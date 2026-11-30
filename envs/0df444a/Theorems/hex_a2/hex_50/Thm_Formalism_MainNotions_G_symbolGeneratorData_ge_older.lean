-- Prove2me | Theorems.hex_a2.hex_50.Thm_Formalism_MainNotions_G_symbolGeneratorData_ge_older
-- name    : Formalism.MainNotions.G.symbolGeneratorData.ge_older
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:36:54.135056+00:00
-- url     : https://prove2.me/theorems/a250879a-a1e2-5c35-9345-ccd58287a293
-- title:
--   symbol Generator Data: ge older
-- statement:
--   The symbol Generator Data construction uses the ge older property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/GeOldest.lean#L121-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/GeOldest.lean#L121-L163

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

theorem Formalism.MainNotions.G.symbolGeneratorData.ge_older (L₁ N₁ : ℕ) (hV : F.Valid L₁ N₁) (hn : Even n') (hr : 1 ≤ r) (j x : ℤ) (hx : x ∈ F.letters j)
    (hW : ¬ F.IsW j x) (y : ℤ) (hy : y ∈ F.letters j) (hE : Even y) (hyx : y < x)
    (hA : ∀ l < r, y ≠ Arow F x l) : y < F.oldest j x ∧ (F.IsW j y ∨ y ∈ F.LLset j) := by sorry
