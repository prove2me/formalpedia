-- Prove2me | Theorems.hex_d1.hex_9e.Thm_Formalism_MainNotions_G_GLWeightTheory_substitution_preserves_mul
-- name    : Formalism.MainNotions.G.GLWeightTheory.substitution_preserves_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:40:28.543413+00:00
-- url     : https://prove2.me/theorems/d19e8eed-37c7-5b75-98cd-2da48b818c83
-- title:
--   GLWeight Theory: substitution preserves mul
-- statement:
--   The GLWeight Theory construction uses the substitution preserves mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/SubstitutionPreservesOfGenerators.lean#L83-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/SubstitutionPreservesOfGenerators.lean#L83-L87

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

theorem Formalism.MainNotions.G.GLWeightTheory.substitution_preserves_mul {h1 h1' h2 h2' : Matrix (Fin n) (Fin n) L} (H1 : SubstitutionPreservesExtension LL S φ W h1 h1')
    (H2 : SubstitutionPreservesExtension LL S φ W h2 h2') : SubstitutionPreservesExtension LL S φ W (h1 * h2) (h2' * h1') := by sorry
