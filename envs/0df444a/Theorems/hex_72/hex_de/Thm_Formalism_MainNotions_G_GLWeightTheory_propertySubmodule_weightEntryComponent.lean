-- Prove2me | Theorems.hex_72.hex_de.Thm_Formalism_MainNotions_G_GLWeightTheory_propertySubmodule_weightEntryComponent
-- name    : Formalism.MainNotions.G.GLWeightTheory.propertySubmodule_weightEntryComponent
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:38:41.406163+00:00
-- url     : https://prove2.me/theorems/72deb20d-9d30-56d5-b9dd-a772791ebe7e
-- title:
--   GLWeight Theory: property Submodule weight Entry Component
-- statement:
--   The GLWeight Theory construction uses the property Submodule weight Entry Component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PropertySubmoduleWeightEntryComponent.lean#L50-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PropertySubmoduleWeightEntryComponent.lean#L50-L97

import Definitions.hex_59.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LaurentCoefficientsMemProperty
import Definitions.hex_83.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PropertySubmoduleWeightEntryComponent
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
variable {R : Type} [Field R] {ι : Type} [Fintype ι] (LL : Letters ι) {n : ℕ} (S : Set ι) (j : Fin n)
  (Pr : ℤ → Prop)

theorem Formalism.MainNotions.G.GLWeightTheory.propertySubmodule_weightEntryComponent (hTo : TorusActsThroughWeight) (a : Fin n) (w : ℤ) (y : MvPolynomial (ι × Fin n) R)
    (hy : y ∈ weightEntryPropertySubmodule LL S j Pr) : weightEntryComponent LL S a w y ∈ weightEntryPropertySubmodule LL S j Pr := by sorry
