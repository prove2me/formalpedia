-- Prove2me | Theorems.hex_c3.hex_4f.Thm_GlobalTheory_Mum_RosComp_right_sum
-- name    : GlobalTheory.Mum.RosComp.right_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:25:21.536646+00:00
-- url     : https://prove2.me/theorems/c34fe25c-d2e3-598c-9bf4-60cf3ef94fc7
-- title:
--   Ros Comp: right sum
-- statement:
--   The Ros Comp construction uses the right sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiGeneratorComponentsTorusExtension.lean#L64-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiGeneratorComponentsTorusExtension.lean#L64-L88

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

theorem GlobalTheory.Mum.RosComp.right_sum {r : ℕ} (y : Fin r → Γ) (g : Fin r → N.Gt) (hy : ∀ k, ev (y k) = (g k).b) (n : Fin r → ℤ)
    (a : Γ) (χ : N.X) (ha : ev a = N.c χ) (h₀ : e₀ a = 1) :
    ℓ a (∏ k, y k ^ n k) - κ (Additive.ofMul ((∏ k, g k ^ n k).s χ)) =
      ∑ k, n k • (ℓ a (y k) - κ (Additive.ofMul ((g k).s χ))) := by sorry
