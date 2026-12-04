-- Prove2me | Theorems.hex_4b.hex_73.Thm_GroundTheory_Automorphic_GodementJacquet_zetaIntegral_sphericalCoeff
-- name    : GroundTheory.Automorphic.GodementJacquet.zetaIntegral_sphericalCoeff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:54:11.436766+00:00
-- url     : https://prove2.me/theorems/4b73bcdf-6b25-53e5-9771-040f47881723
-- title:
--   Godement Jacquet: zeta Integral spherical Coeff
-- statement:
--   The Godement Jacquet construction uses the zeta Integral spherical Coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJUnramified.lean#L206-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJUnramified.lean#L206-L260

import Mathlib
import Definitions.hex_87.hex_42.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedCosets
import Definitions.hex_c6.hex_61.Def_GroundTheory_AutomorphicForms_GL2_GJUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa MeasureTheory Polynomial Spherical HeckeAlgebra
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}

theorem GroundTheory.Automorphic.GodementJacquet.zetaIntegral_sphericalCoeff [π.IsIrreducible] (hπ : IsAdmissible π)
    (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure] {z : Fin n → ℂˣ}
    (hz : IsSatakeParameter π μ z) {v₀ : V} (hv₀ : v₀ ∈ fixedVectors π (integralGL F n))
    {ℓ₀ : Module.Dual ℂ V} (hℓ₀s : ℓ₀ ∈ smoothVectors (Representation.dual π)) (hℓ₀ : ℓ₀ v₀ = 1) :
    ∃ s₀ : ℝ, ∀ s : ℂ, s₀ < s.re → (∀ i, ‖(z i : ℂ) * qs F s‖ < 1) ∧
      zetaIntegral μ (integralIndicator F n) (matrixCoeff π v₀ ℓ₀) s =
        (μ.real (integralGL F n : Set (GL (Fin n) F)) : ℂ) * ∏ i, (1 - (z i : ℂ) * qs F s)⁻¹ := by sorry
