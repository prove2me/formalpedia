-- Prove2me | Theorems.hex_af.hex_8e.Thm_Formalism_MainNotions_G_GLWeightTheory_generatedSubmodule_le_of_stable
-- name    : Formalism.MainNotions.G.GLWeightTheory.generatedSubmodule_le_of_stable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:35:54.92774+00:00
-- url     : https://prove2.me/theorems/af8ef1a6-7aff-5d33-9b79-300d8fe20bc9
-- title:
--   GLWeight Theory: generated Submodule le of stable
-- statement:
--   The GLWeight Theory construction uses the generated Submodule le of stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectionCommutesOperators.lean#L93-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectionCommutesOperators.lean#L93-L96

import Definitions.hex_63.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_StableSubspaceCompleteReducibility
import Definitions.hex_68.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectionCommutesOperators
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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V)
variable {E}

theorem Formalism.MainNotions.G.GLWeightTheory.generatedSubmodule_le_of_stable {T : Submodule K V} (hT : IsStableUnderOperators E T) {x : V} (hx : x ∈ T) : generatedSubmodule E x ≤ T := by sorry
