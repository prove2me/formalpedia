-- Prove2me | Theorems.hex_bf.hex_39.Thm_Formalism_MainNotions_G_symbolGeneratorData_support_weight_mul_lower
-- name    : Formalism.MainNotions.G.symbolGeneratorData.support_weight_mul_lower
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:56:45.40113+00:00
-- url     : https://prove2.me/theorems/bf396292-5c29-559d-bd53-8bdf029c43d6
-- title:
--   symbol Generator Data: support weight mul lower
-- statement:
--   The symbol Generator Data construction uses the support weight mul lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L43-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L43-L49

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
variable {R σ : Type*} [CommRing R] (wt : σ → ℕ)

theorem Formalism.MainNotions.G.symbolGeneratorData.support_weight_mul_lower {f g : MvPolynomial σ R} {a b : ℕ}
    (hf : ∀ m ∈ f.support, a ≤ Finsupp.weight wt m) (hg : ∀ m ∈ g.support, b ≤ Finsupp.weight wt m) :
    ∀ m ∈ (f * g).support, a + b ≤ Finsupp.weight wt m := by sorry
