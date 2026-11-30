-- Prove2me | Theorems.hex_54.hex_ae.Thm_UpperTheory_V_UnitaryThreeInertia_lt_torus
-- name    : UpperTheory.V.UnitaryThreeInertia.lt_torus
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:26:05.030514+00:00
-- url     : https://prove2.me/theorems/54ae4700-f51a-54fd-8831-7fbe91d1bd3b
-- title:
--   Unitary Three Inertia: lt torus
-- statement:
--   The Unitary Three Inertia construction uses the lt torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/LtTorus.lean#L112-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/LtTorus.lean#L112-L272

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_b8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LtZhat
import Definitions.hex_54.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LtTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
open UpperTheory.V.UnitaryThreeInertia.LtTorus

theorem UpperTheory.V.UnitaryThreeInertia.lt_torus :
    ∀ {O R R' D : Type} [CommRing O] [IsLocalRing O] [CommRing R] [IsLocalRing R] [Algebra O R] [Finite R] [CommRing R'] [IsLocalRing R'] [Algebra O R'] [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
      (A : Subalgebra O R) (p : R →ₐ[O] R'), Function.Surjective p → ∀ (η : D →* ℤˣ) (Ψ : D →* Oˣ) (I : Subgroup D) (φ : D),
      (I ⊔ Subgroup.zpowers φ).topologicalClosure = ⊤ →
      (∀ n : ℕ, 0 < n → ∃ d : D →* Multiplicative (ZMod n), IsLocallyConstant d ∧ (∀ s ∈ I, d s = 1) ∧ d φ = Multiplicative.ofAdd 1) →
      IsLocallyConstant η → (∀ s ∈ I, η s = 1) → (IsLocallyConstant fun g => algebraMap O R (Ψ g : O)) →
      ∀ u' : D →* GG 3 R', HasMult η u' → IsLocallyConstant (mats u') → (∀ g, (u' g).mat.IsDiag) → (∀ g a, ∃ y ∈ A, p y = (u' g).mat a a) →
      (∀ s ∈ I, ∀ a, (u' s).mat a a = algebraMap O R' (psi Ψ a s)) →
      ∃ u : D →* GG 3 R, push p u = u' ∧ IsLocallyConstant (mats u) ∧ (∀ g, (u g).mat.IsDiag) ∧ (∀ g a, (u g).mat a a ∈ A) ∧
        ∀ s ∈ I, ∀ a, (u s).mat a a = algebraMap O R (psi Ψ a s) := by sorry
