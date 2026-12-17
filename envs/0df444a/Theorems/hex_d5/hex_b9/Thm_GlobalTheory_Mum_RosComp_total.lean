-- Prove2me | Theorems.hex_d5.hex_b9.Thm_GlobalTheory_Mum_RosComp_total
-- name    : GlobalTheory.Mum.RosComp.total
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:26:15.82397+00:00
-- url     : https://prove2.me/theorems/d5b9feda-9e76-5d1c-aff7-03a332e5ac3c
-- title:
--   Ros Comp: total
-- statement:
--   The Ros Comp construction uses the total property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiGeneratorComponentsTorusExtension.lean#L105-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiGeneratorComponentsTorusExtension.lean#L105-L133

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_e7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensFacts
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
import Definitions.hex_01.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GtRelVIff
import Definitions.hex_78.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiAdjTensorPowerIntMatrixEndomorphism
import Definitions.hex_80.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiGeneratorComponentsTorusExtension
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory.Ex GlobalTheory.Mum.TensTor
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.RosComp
variable {O : Type} [CommRing O] {N : NumD O} {Γ Γ₀ Q : Type} [CommGroup Γ] [CommGroup Γ₀] [AddCommGroup Q]
  (ev : Γ →* N.A) (e₀ : Γ →* Γ₀) (ℓ : Γ → Γ → Q) (κ : Additive Oˣ →+ Q)
variable (hs : ∀ a b, ℓ a b = ℓ b a)
  (hc : ∀ a a' b, e₀ b = 1 → ℓ (a * a') b = ℓ a b + ℓ a' b - κ (Additive.ofMul (N.θ (ev a) (ev a') (ev b))))
include hs hc

theorem GlobalTheory.Mum.RosComp.total {r : ℕ} (W A A' : Matrix (Fin r) (Fin r) ℤ)
    (h : A.transpose * (W + W.transpose) = (W + W.transpose) * A') (x y a b : Fin r → Γ) (χ χ₁ : Fin r → N.X)
    (g : Fin r → N.Gt) (hx : ∀ k, ev (x k) = N.c (χ k)) (hy : ∀ k, ev (y k) = (g k).b) (x₀ : ∀ k, e₀ (x k) = 1)
    (y₀ : ∀ k, e₀ (y k) = 1) (ha : ∀ i, a i = ∏ k, x k ^ A i k) (hb : ∀ i, b i = ∏ k, y k ^ A' i k)
    (h₁ : ∀ i, χ₁ i = ∑ k, A i k • χ k) :
    ∑ i, ∑ j, W i j • ℓ (a i * y i) (a j * y j) - ∑ i, ∑ j, W i j • ℓ (a i) (a j) - ∑ i, ∑ j, W i j • ℓ (y i) (y j) -
      ∑ i, ∑ j, W i j • ℓ (x i * b i) (x j * b j) + ∑ i, ∑ j, W i j • ℓ (x i) (x j) + ∑ i, ∑ j, W i j • ℓ (b i) (b j) =
      κ (Additive.ofMul (PVu W χ₁ g)) - κ (Additive.ofMul (PVu W χ (fun i => ∏ k, g k ^ A' i k))) := by sorry
