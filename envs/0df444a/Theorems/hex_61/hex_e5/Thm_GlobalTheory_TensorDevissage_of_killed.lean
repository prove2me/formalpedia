-- Prove2me | Theorems.hex_61.hex_e5.Thm_GlobalTheory_TensorDevissage_of_killed
-- name    : GlobalTheory.TensorDevissage.of_killed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:37:44.734457+00:00
-- url     : https://prove2.me/theorems/61e5c229-0329-5343-b0ff-c46793c2db1a
-- title:
--   Tensor Devissage: of killed
-- statement:
--   The Tensor Devissage construction uses the of killed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorRationalInjectivity.lean#L84-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorRationalInjectivity.lean#L84-L128

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_af.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorRationalInjectivity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.TensorDevissage
variable {A : Type} [CommRing A] {I : Type} {B : I → Type} [∀ i, CommRing (B i)]
variable (φ : ∀ i, A →+* B i)

theorem GlobalTheory.TensorDevissage.of_killed [Module.Flat ℤ A] [∀ i, Module.Flat ℤ (B i)]
    (hP : ∀ p : ℕ, p.Prime → JointInj φ (ZMod p)) :
    ∀ (k : ℕ), 0 < k → ∀ (C : Type) [AddCommGroup C] (t : ℤ →ₗ[ℤ] C),
      Function.Surjective t → t k = 0 → JointInj φ C := by sorry
