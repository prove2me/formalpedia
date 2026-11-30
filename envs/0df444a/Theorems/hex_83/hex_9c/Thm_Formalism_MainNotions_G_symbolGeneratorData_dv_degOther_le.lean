-- Prove2me | Theorems.hex_83.hex_9c.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_degOther_le
-- name    : Formalism.MainNotions.G.symbolGeneratorData.dv_degOther_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:02:41.734114+00:00
-- url     : https://prove2.me/theorems/839c4e34-19f6-47f0-94c4-3601cd348e9e
-- title:
--   symbol Generator Data: dv deg Other le
-- statement:
--   The symbol Generator Data construction uses the dv deg Other le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L387-L414
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L387-L414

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
variable {n' r : ℕ} [NeZero n'] {F : Frames n' r} {L₁ N₁ : ℕ}
variable {O : Type} [CommRing O] {K : ℕ}

theorem Formalism.MainNotions.G.symbolGeneratorData.dv_degOther_le (j : ℤ) (i : Fin (Mj F j)) (A : Fin r → Fin (Mj F j))
    (hA : ∀ l : Fin r, eL F j (A l) = Arow F (eL F j i) l.val) (d' : Fin (Mj F j) → ℕ) (dd : ℤ → ℕ)
    (hdd : ∀ a, d' a ≤ dd (eL F j a)) :
    otherVectorDegree (LLs F j).toLetters {y | y < i} A d' ≤
      ∑ y ∈ (F.letters j).filter (fun y => Even y ∧ y < eL F j i ∧ ∀ l < r, y ≠ Arow F (eL F j i) l), dd y := by sorry
