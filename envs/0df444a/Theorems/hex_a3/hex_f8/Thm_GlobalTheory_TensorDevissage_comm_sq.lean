-- Prove2me | Theorems.hex_a3.hex_f8.Thm_GlobalTheory_TensorDevissage_comm_sq
-- name    : GlobalTheory.TensorDevissage.comm_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T05:21:18.613879+00:00
-- url     : https://prove2.me/theorems/a3f83921-5cda-5a5b-aa03-29486936c0b2
-- title:
--   Tensor Devissage: comm sq
-- statement:
--   The Tensor Devissage construction uses the comm sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorRationalInjectivity.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorRationalInjectivity.lean#L18-L23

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

theorem GlobalTheory.TensorDevissage.comm_sq {L L' : Type} [AddCommGroup L] [AddCommGroup L'] (g : L →ₗ[ℤ] L') (i : I)
    (h : A ⊗[ℤ] L) :
    LinearMap.rTensor L' (φ i).toAddMonoidHom.toIntLinearMap (LinearMap.lTensor A g h) =
      LinearMap.lTensor (B i) g (LinearMap.rTensor L (φ i).toAddMonoidHom.toIntLinearMap h) := by sorry
