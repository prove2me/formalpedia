-- Prove2me | Theorems.hex_7c.hex_64.Thm_Formalism_RepresentationBoundsCohomology_N2_natCast_pow_smul
-- name    : Formalism.RepresentationBoundsCohomology.N2.natCast_pow_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:19:09.960763+00:00
-- url     : https://prove2.me/theorems/7c649b7d-6d22-4a5a-99d6-3dedf9338411
-- title:
--   N2: nat Cast pow smul
-- statement:
--   The N2 construction uses the nat Cast pow smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/LiftExistsSecondCase.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/LiftExistsSecondCase.lean#L44-L45

import Definitions.hex_e8.hex_18.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_GrothendieckTopDegree
import Definitions.hex_32.hex_23.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_PhiOnto
import Definitions.hex_4b.hex_28.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_LiftExistsSecondCase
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

theorem Formalism.RepresentationBoundsCohomology.N2.natCast_pow_smul (e : ℕ) (n : D) : ((ℓ : A) ^ e) • n = ((ℓ : ℤ_[ℓ]) ^ e) • n := by sorry
