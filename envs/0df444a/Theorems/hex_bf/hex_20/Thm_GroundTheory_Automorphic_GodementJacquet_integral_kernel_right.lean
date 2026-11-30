-- Prove2me | Theorems.hex_bf.hex_20.Thm_GroundTheory_Automorphic_GodementJacquet_integral_kernel_right
-- name    : GroundTheory.Automorphic.GodementJacquet.integral_kernel_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:12:18.906797+00:00
-- url     : https://prove2.me/theorems/bf20a5c9-c6ad-5e7b-b4dd-36491b27381b
-- title:
--   Godement Jacquet: integral kernel right
-- statement:
--   The Godement Jacquet construction uses the integral kernel right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockKernel.lean#L428-L519
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockKernel.lean#L428-L519

import Mathlib
import Definitions.hex_9d.hex_43.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockConv
import Definitions.hex_f3.hex_af.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open GLnLocal MeasureTheory Measure GJMatrix ValuativeRel
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {m : ℕ} [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]
variable [NeZero m] {α : ℂ} {c : GL (Fin m) F → ℂ}

theorem GroundTheory.Automorphic.GodementJacquet.integral_kernel_right (hc : IsCentralCoeff m α c) (μ : Measure (GL (Fin m) F))
    [μ.IsHaarMeasure] {ψ : AddChar F Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
    {Φ Ψ : Matrix (Fin m) (Fin m) F → ℂ} (hΦ : IsSchwartzBruhat Φ) (hΨ : IsSchwartzBruhat Ψ)
    {s : ℂ} (hs : ‖α * qs F s ^ m‖ < 1)
    (hs' : ((LocalField.residueCard F : ℝ) ^ m) ^ (-(m : ℤ)) < ‖α * qs F s ^ m‖)
    {κ : ℝ≥0} (hκint : ∀ f : Matrix (Fin m) (Fin m) F → ℂ,
      ∫ g, f (g : Matrix (Fin m) (Fin m) F) * detPow g (m : ℂ) ∂μ =
        (κ : ℝ) • ∫ X, f X ∂matrixMeasure (n := Fin m) (LocalField.selfDualMeasure ψ))
    (hκlint : ∀ f : Matrix (Fin m) (Fin m) F → ℝ≥0∞, Measurable f →
      ∫⁻ g, f (g : Matrix (Fin m) (Fin m) F) * (detModulusPow g : ℝ≥0∞) ∂μ =
        κ * ∫⁻ X, f X ∂matrixMeasure (n := Fin m) (LocalField.selfDualMeasure ψ)) :
    ∫ g, Φ (g : Matrix (Fin m) (Fin m) F) * detPow g s *
        (∫ h, localMatrixFourier ψ Ψ (h : Matrix (Fin m) (Fin m) F) * detPow h (m - s) *
          c (g * h⁻¹) ∂μ) ∂μ =
      ∫ y, detPow y s * c y * ((κ : ℝ) • ∫ X, Φ ((y : Matrix (Fin m) (Fin m) F) * X) *
        localMatrixFourier ψ Ψ X ∂matrixMeasure (n := Fin m)
          (LocalField.selfDualMeasure ψ)) ∂μ := by sorry
