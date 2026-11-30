-- Prove2me | Theorems.hex_a4.hex_c1.Thm_Formalism_MainNotions_G_symbolGeneratorData_normal_iff_letter_column
-- name    : Formalism.MainNotions.G.symbolGeneratorData.normal_iff_letter_column
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:56:07.434854+00:00
-- url     : https://prove2.me/theorems/a4c18287-9682-502d-bf1e-587e9fa36505
-- title:
--   symbol Generator Data: normal iff letter column
-- statement:
--   The symbol Generator Data construction uses the normal iff letter column property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L161-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L161-L178

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_b0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LetterWeightPos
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
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ) (p : ℕ)
variable (K : ℕ)

theorem Formalism.MainNotions.G.symbolGeneratorData.normal_iff_letter_column (hn : Even n') (v : Fin (Mj F j) × Fin (r + K)) :
    (((LLs F j).toLetters.vec v.1 = true ∧ r ≤ v.2.val) ∨ ((LLs F j).toLetters.vec v.1 = false ∧ v.2.val < r)) ↔
      IsNormal r (rho F j (r + K) v) := by sorry
