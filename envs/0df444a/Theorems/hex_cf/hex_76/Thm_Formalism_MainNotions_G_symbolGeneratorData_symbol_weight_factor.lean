-- Prove2me | Theorems.hex_cf.hex_76.Thm_Formalism_MainNotions_G_symbolGeneratorData_symbol_weight_factor
-- name    : Formalism.MainNotions.G.symbolGeneratorData.symbol_weight_factor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:56:44.122802+00:00
-- url     : https://prove2.me/theorems/cf767d28-f742-57a5-ba01-04fcfba3dc6a
-- title:
--   symbol Generator Data: symbol weight factor
-- statement:
--   The symbol Generator Data construction uses the symbol weight factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L180-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L180-L186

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

theorem Formalism.MainNotions.G.symbolGeneratorData.symbol_weight_factor (hn : Even n') (v : Fin (Mj F j) × Fin (r + K)) :
    symWt (r := r) (K := K) (LLs F j).toLetters (omL F j p) v =
      omL F j p v.1 * normalVariableWeight n' (r + K) r (rho F j (r + K) v) := by sorry
