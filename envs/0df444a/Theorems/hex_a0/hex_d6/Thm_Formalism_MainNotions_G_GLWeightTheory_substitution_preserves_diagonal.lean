-- Prove2me | Theorems.hex_a0.hex_d6.Thm_Formalism_MainNotions_G_GLWeightTheory_substitution_preserves_diagonal
-- name    : Formalism.MainNotions.G.GLWeightTheory.substitution_preserves_diagonal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:44:33.645366+00:00
-- url     : https://prove2.me/theorems/a0d64061-2853-4cb8-b7a9-53b78918dbd3
-- title:
--   GLWeight Theory: substitution preserves diagonal
-- statement:
--   The GLWeight Theory construction uses the substitution preserves diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/SubstitutionPreservesOfGenerators.lean#L99-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/SubstitutionPreservesOfGenerators.lean#L99-L115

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

theorem Formalism.MainNotions.G.GLWeightTheory.substitution_preserves_diagonal (hTo : TorusActsThroughWeight) (hGr : BinomialStableContainsComponents) (hW : ∀ a k, ∀ x ∈ W, binomPol R LL S a k x ∈ W)
    (D : Fin n → Lˣ) :
    SubstitutionPreservesExtension LL S φ W (Matrix.diagonal fun a => ((D a : Lˣ) : L)) (Matrix.diagonal fun a => (((D a)⁻¹ : Lˣ) : L)) := by sorry
