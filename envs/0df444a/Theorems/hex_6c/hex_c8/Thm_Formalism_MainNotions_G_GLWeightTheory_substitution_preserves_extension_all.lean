-- Prove2me | Theorems.hex_6c.hex_c8.Thm_Formalism_MainNotions_G_GLWeightTheory_substitution_preserves_extension_all
-- name    : Formalism.MainNotions.G.GLWeightTheory.substitution_preserves_extension_all
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:56:36.983035+00:00
-- url     : https://prove2.me/theorems/6cc84a55-1354-54ca-a584-7050141af5f0
-- title:
--   GLWeight Theory: substitution preserves extension all
-- statement:
--   The GLWeight Theory construction uses the substitution preserves extension all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/SubstitutionPreservesOfGenerators.lean#L117-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/SubstitutionPreservesOfGenerators.lean#L117-L155

import Definitions.hex_83.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PropertySubmoduleWeightEntryComponent
import Definitions.hex_e2.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_SubstitutionPreservesOfGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {R : Type} [Field R] {ι : Type} [Fintype ι] (LL : Letters ι) {n : ℕ} (S : Set ι)
  {L : Type} [Field L] (φ : R →+* L) (W : Submodule R (MvPolynomial (ι × Fin n) R))

theorem Formalism.MainNotions.G.GLWeightTheory.substitution_preserves_extension_all (hT : TransvectionExpansion) (hTo : TorusActsThroughWeight) (hGr : BinomialStableContainsComponents)
    (hW1 : ∀ a b k, a ≠ b → ∀ x ∈ W, divPow R LL S a b k x ∈ W)
    (hW2 : ∀ a k, ∀ x ∈ W, binomPol R LL S a k x ∈ W)
    (h h' : Matrix (Fin n) (Fin n) L) (hh : h * h' = 1) : SubstitutionPreservesExtension LL S φ W h h' := by sorry
