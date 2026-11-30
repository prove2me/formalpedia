-- Prove2me | Theorems.hex_96.hex_e3.Thm_Formalism_RepresentationBoundsCohomology_N2_aeval_mem
-- name    : Formalism.RepresentationBoundsCohomology.N2.aeval_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T20:07:07.080825+00:00
-- url     : https://prove2.me/theorems/96e353c8-969c-49ef-a9f8-38cc398946d6
-- title:
--   N2: aeval mem
-- statement:
--   The N2 construction uses the aeval mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/LiftExistsSecondCase.lean#L56-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/LiftExistsSecondCase.lean#L56-L70

import Definitions.hex_e8.hex_18.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_GrothendieckTopDegree
import Definitions.hex_32.hex_23.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_PhiOnto
import Definitions.hex_4b.hex_28.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_LiftExistsSecondCase
import Theorems.hex_3b.hex_ec.Thm_Formalism_LIFT_GradedDegree_aeval_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
open Polynomial Formalism.CoboundaryTransfers
variable {ℓ : ℕ} [Fact ℓ.Prime] {A : Type} [CommRing A] [Algebra ℤ_[ℓ] A] {B : Base ℤ_[ℓ] A} {M : ℕ}
  {D D' : Type} [AddCommGroup D] [Module A D] [Module ℤ_[ℓ] D] [IsScalarTower ℤ_[ℓ] A D]
  [AddCommGroup D'] [Module A D'] [Module ℤ_[ℓ] D'] [IsScalarTower ℤ_[ℓ] A D']

theorem Formalism.RepresentationBoundsCohomology.N2.aeval_mem (N : Submodule ℤ_[ℓ] D) (γ : D →ₗ[ℤ_[ℓ]] D) (h : ∀ n ∈ N, γ n ∈ N)
    (R : ℤ_[ℓ][X]) : ∀ n ∈ N, aeval γ R n ∈ N := by sorry
