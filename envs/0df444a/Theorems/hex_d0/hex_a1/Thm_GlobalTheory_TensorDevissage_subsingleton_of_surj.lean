-- Prove2me | Theorems.hex_d0.hex_a1.Thm_GlobalTheory_TensorDevissage_subsingleton_of_surj
-- name    : GlobalTheory.TensorDevissage.subsingleton_of_surj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:38:10.485712+00:00
-- url     : https://prove2.me/theorems/d0a193ad-ac3d-50b4-ab0b-c69573a01892
-- title:
--   Tensor Devissage: subsingleton of surj
-- statement:
--   The Tensor Devissage construction uses the subsingleton of surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorRationalInjectivity.lean#L60-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorRationalInjectivity.lean#L60-L65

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

theorem GlobalTheory.TensorDevissage.subsingleton_of_surj {C : Type} [AddCommGroup C] (t : ℤ →ₗ[ℤ] C)
    (ht : Function.Surjective t) (h0 : ∀ n, t n = 0) : Subsingleton C := by sorry
