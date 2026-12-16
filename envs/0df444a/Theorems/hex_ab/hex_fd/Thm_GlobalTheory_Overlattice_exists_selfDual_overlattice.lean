-- Prove2me | Theorems.hex_ab.hex_fd.Thm_GlobalTheory_Overlattice_exists_selfDual_overlattice
-- name    : GlobalTheory.Overlattice.exists_selfDual_overlattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:32:18.891159+00:00
-- url     : https://prove2.me/theorems/abfd36eb-66ba-54f7-878c-caba948f8001
-- title:
--   Overlattice: exists self Dual overlattice
-- statement:
--   The Overlattice construction uses the exists self Dual overlattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnimodularOverlatticeRiemannForm.lean#L70-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnimodularOverlatticeRiemannForm.lean#L70-L105

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_54.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnimodularOverlatticeRiemannForm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.TorusRM
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Overlattice

theorem GlobalTheory.Overlattice.exists_selfDual_overlattice {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ x y, B y x = - B x y) (Λ : Submodule ℤ V) (hΛ : ∀ a ∈ Λ, ∀ b ∈ Λ, ∃ n : ℤ, B a b = n) :
    ∃ Λ₁ : Submodule ℤ V, Λ ≤ Λ₁ ∧ (∀ a ∈ Λ₁, ∀ b ∈ Λ₁, ∃ n : ℤ, B a b = n) ∧
      ∀ x, (∀ l ∈ Λ₁, ∃ n : ℤ, B x l = n) → x ∈ Λ₁ := by sorry
