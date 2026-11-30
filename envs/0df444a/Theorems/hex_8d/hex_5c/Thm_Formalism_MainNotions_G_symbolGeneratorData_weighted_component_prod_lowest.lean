-- Prove2me | Theorems.hex_8d.hex_5c.Thm_Formalism_MainNotions_G_symbolGeneratorData_weighted_component_prod_lowest
-- name    : Formalism.MainNotions.G.symbolGeneratorData.weighted_component_prod_lowest
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:00:36.063017+00:00
-- url     : https://prove2.me/theorems/8d5cf49c-ade2-55bf-9151-6f8b16c04c55
-- title:
--   symbol Generator Data: weighted component prod lowest
-- statement:
--   The symbol Generator Data construction uses the weighted component prod lowest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L51-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L51-L65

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

theorem Formalism.MainNotions.G.symbolGeneratorData.weighted_component_prod_lowest {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R) (o : ι → ℕ)
    (hf : ∀ c ∈ s, ∀ m ∈ (f c).support, o c ≤ Finsupp.weight wt m) :
    (∀ m ∈ (∏ c ∈ s, f c).support, ∑ c ∈ s, o c ≤ Finsupp.weight wt m) ∧
    weightedHomogeneousComponent wt (∑ c ∈ s, o c) (∏ c ∈ s, f c) =
      ∏ c ∈ s, weightedHomogeneousComponent wt (o c) (f c) := by sorry
