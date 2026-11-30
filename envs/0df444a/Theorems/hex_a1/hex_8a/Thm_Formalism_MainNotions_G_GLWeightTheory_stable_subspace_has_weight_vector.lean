-- Prove2me | Theorems.hex_a1.hex_8a.Thm_Formalism_MainNotions_G_GLWeightTheory_stable_subspace_has_weight_vector
-- name    : Formalism.MainNotions.G.GLWeightTheory.stable_subspace_has_weight_vector
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:38:33.706104+00:00
-- url     : https://prove2.me/theorems/a18a02dd-ce84-5662-86e1-b69253dd42b7
-- title:
--   GLWeight Theory: stable subspace has weight vector
-- statement:
--   The GLWeight Theory construction uses the stable subspace has weight vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LagrangeProjectorPreservesStable.lean#L182-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LagrangeProjectorPreservesStable.lean#L182-L194

import Definitions.hex_b3.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorFixedMem
import Definitions.hex_3e.hex_68.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsotypicStableUnderOperators
import Definitions.hex_f9.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LagrangeProjectorPreservesStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.GLWeightTheory.stable_subspace_has_weight_vector (E : GLOps n K V) (t : Finset (Fin n → ℤ))
    (ht : (⊤ : Submodule K V) ≤ ⨆ mu ∈ t, weightSp E mu) (U : Submodule K V)
    (hU : ∀ a, ∀ x ∈ U, E a a x ∈ U) (hne : U ≠ ⊥) :
    ∃ mu ∈ t, ∃ x ∈ U, x ≠ 0 ∧ x ∈ weightSp E mu := by sorry
