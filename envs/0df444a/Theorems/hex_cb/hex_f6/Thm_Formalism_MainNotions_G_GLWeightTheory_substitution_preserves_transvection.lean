-- Prove2me | Theorems.hex_cb.hex_f6.Thm_Formalism_MainNotions_G_GLWeightTheory_substitution_preserves_transvection
-- name    : Formalism.MainNotions.G.GLWeightTheory.substitution_preserves_transvection
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:45:13.078218+00:00
-- url     : https://prove2.me/theorems/cbf6b14a-d525-52e3-899d-b28f45d983f9
-- title:
--   GLWeight Theory: substitution preserves transvection
-- statement:
--   The GLWeight Theory construction uses the substitution preserves transvection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/SubstitutionPreservesOfGenerators.lean#L89-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/SubstitutionPreservesOfGenerators.lean#L89-L97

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

theorem Formalism.MainNotions.G.GLWeightTheory.substitution_preserves_transvection (hT : TransvectionExpansion) (hW : ∀ a b k, a ≠ b → ∀ x ∈ W, divPow R LL S a b k x ∈ W)
    (a b : Fin n) (hab : a ≠ b) (t : L) :
    SubstitutionPreservesExtension LL S φ W (Matrix.transvection a b t) (Matrix.transvection a b (-t)) := by sorry
