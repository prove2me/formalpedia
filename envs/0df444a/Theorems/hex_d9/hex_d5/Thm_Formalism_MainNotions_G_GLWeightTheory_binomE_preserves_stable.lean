-- Prove2me | Theorems.hex_d9.hex_d5.Thm_Formalism_MainNotions_G_GLWeightTheory_binomE_preserves_stable
-- name    : Formalism.MainNotions.G.GLWeightTheory.binomE_preserves_stable
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:33:17.03017+00:00
-- url     : https://prove2.me/theorems/d9d5c938-d49c-5d97-a1e0-8a813ac02f29
-- title:
--   GLWeight Theory: binom E preserves stable
-- statement:
--   The GLWeight Theory construction uses the binom E preserves stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectionCommutesOperators.lean#L117-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectionCommutesOperators.lean#L117-L126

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

theorem Formalism.MainNotions.G.GLWeightTheory.binomE_preserves_stable {W : Submodule K V} (hW : IsStableUnderOperators E W) (a : Fin n) (k : ℕ) {x : V} (hx : x ∈ W) :
    binomE E a k x ∈ W := by sorry
