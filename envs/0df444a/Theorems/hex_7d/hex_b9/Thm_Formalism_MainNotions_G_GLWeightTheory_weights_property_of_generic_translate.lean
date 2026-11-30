-- Prove2me | Theorems.hex_7d.hex_b9.Thm_Formalism_MainNotions_G_GLWeightTheory_weights_property_of_generic_translate
-- name    : Formalism.MainNotions.G.GLWeightTheory.weights_property_of_generic_translate
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:39:05.241127+00:00
-- url     : https://prove2.me/theorems/7db9b3a6-32dd-55c5-991f-57fc36d9ba0f
-- title:
--   GLWeight Theory: weights property of generic translate
-- statement:
--   The GLWeight Theory construction uses the weights property of generic translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PropertySubmoduleWeightEntryComponent.lean#L123-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PropertySubmoduleWeightEntryComponent.lean#L123-L152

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

theorem Formalism.MainNotions.G.GLWeightTheory.weights_property_of_generic_translate (hT : TransvectionExpansion) (hTo : TorusActsThroughWeight) (hSp : GenericMonomialsSpecialise) (G : MvPolynomial (ι × Fin n) R)
    (hG : ∀ m ∈ (genericTranslate LL S G).support, Pr (wtS LL S m j)) :
    ∀ mu ∈ polWts LL S (polGenSub R LL S G), Pr (mu j) := by sorry
