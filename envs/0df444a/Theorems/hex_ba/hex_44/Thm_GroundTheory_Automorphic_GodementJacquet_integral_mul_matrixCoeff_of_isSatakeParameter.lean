-- Prove2me | Theorems.hex_ba.hex_44.Thm_GroundTheory_Automorphic_GodementJacquet_integral_mul_matrixCoeff_of_isSatakeParameter
-- name    : GroundTheory.Automorphic.GodementJacquet.integral_mul_matrixCoeff_of_isSatakeParameter
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:17:01.338871+00:00
-- url     : https://prove2.me/theorems/ba44e303-5403-5c16-ab80-c5d4e0a99723
-- title:
--   Godement Jacquet: integral mul matrix Coeff of is Satake Parameter
-- statement:
--   The Godement Jacquet construction uses the integral mul matrix Coeff of is Satake Parameter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJUnramified.lean#L188-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJUnramified.lean#L188-L198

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

theorem GroundTheory.Automorphic.GodementJacquet.integral_mul_matrixCoeff_of_isSatakeParameter {μ : Measure (GL (Fin n) F)}
    [μ.IsHaarMeasure] {z : Fin n → ℂˣ} (hz : IsSatakeParameter π μ z) {v₀ : V}
    (hv₀ : v₀ ∈ fixedVectors π (integralGL F n)) (ℓ₀ : Module.Dual ℂ V)
    (h : SphericalHecke μ (F := F) (n := n)) :
    ∫ g, (h : HeckeAlgebra μ) g * matrixCoeff π v₀ ℓ₀ g ∂μ =
      evalAt z (satakeTransform μ h) * ℓ₀ v₀ := by sorry
