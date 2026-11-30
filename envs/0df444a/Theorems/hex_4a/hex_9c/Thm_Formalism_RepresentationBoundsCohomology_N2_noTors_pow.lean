-- Prove2me | Theorems.hex_4a.hex_9c.Thm_Formalism_RepresentationBoundsCohomology_N2_noTors_pow
-- name    : Formalism.RepresentationBoundsCohomology.N2.noTors_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:34:45.314035+00:00
-- url     : https://prove2.me/theorems/4a9ce2f7-26e2-45b0-83fd-b213cd77f520
-- title:
--   N2: no Tors pow
-- statement:
--   The N2 construction uses the no Tors pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/EtaleClosedPointLiftsSimpleRootsMonic.lean#L44-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/EtaleClosedPointLiftsSimpleRootsMonic.lean#L44-L58

import Definitions.hex_4b.hex_28.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_LiftExistsSecondCase
import Definitions.hex_a3.hex_f6.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_UnitLemmaCaseALevelZero
import Definitions.hex_6c.hex_b7.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_EtaleClosedPointLiftsSimpleRootsMonic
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
  {D₀ D₁ D₂ : Type}
  [AddCommGroup D₀] [Module A D₀] [Module ℤ_[ℓ] D₀] [IsScalarTower ℤ_[ℓ] A D₀]
  [AddCommGroup D₁] [Module A D₁] [Module ℤ_[ℓ] D₁] [IsScalarTower ℤ_[ℓ] A D₁]
  [AddCommGroup D₂] [Module A D₂] [Module ℤ_[ℓ] D₂] [IsScalarTower ℤ_[ℓ] A D₂]
  {W₀ : WachMod B M D₀} {W₁ : WachMod B M D₁} {W₂ : WachMod B M D₂}

theorem Formalism.RepresentationBoundsCohomology.N2.noTors_pow (W : WachMod B M D₀)
    (hZ : ∀ y, W.QInv y → (ℓ : ℤ_[ℓ]) • y ∈ W.N → y ∈ W.N) (k : ℕ) :
    ∀ y, W.QInv y → ((ℓ : ℤ_[ℓ]) ^ k) • y ∈ W.N → y ∈ W.N := by sorry
