-- Prove2me | Theorems.hex_54.hex_96.Thm_Formalism_MainNotions_G_GLWeightTheory_lattice_fg_of_integral_functionals
-- name    : Formalism.MainNotions.G.GLWeightTheory.lattice_fg_of_integral_functionals
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:32:26.464048+00:00
-- url     : https://prove2.me/theorems/54963b35-206d-5ef9-8468-fd86dad7a8e3
-- title:
--   GLWeight Theory: lattice fg of integral functionals
-- statement:
--   The GLWeight Theory construction uses the lattice fg of integral functionals property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/GlOperatorMemIntegralEnveloping.lean#L138-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/GlOperatorMemIntegralEnveloping.lean#L138-L180

import Definitions.hex_a8.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExistsHighestCoordinateFunctional
import Definitions.hex_96.hex_e4.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GlOperatorMemIntegralEnveloping
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {n : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]

theorem Formalism.MainNotions.G.GLWeightTheory.lattice_fg_of_integral_functionals {W : Type*} [AddCommGroup W] [Module (KK O) W] [Module O W] [IsScalarTower O (KK O) W]
    [FiniteDimensional (KK O) W] (N : Submodule O W) (Xi : Set (W →ₗ[KK O] KK O))
    (hsep : ∀ w, (∀ ξ ∈ Xi, ξ w = 0) → w = 0)
    (hint : ∀ ξ ∈ Xi, ∀ w ∈ N, ∃ c : O, ξ w = algebraMap O (KK O) c) : N.FG := by sorry
