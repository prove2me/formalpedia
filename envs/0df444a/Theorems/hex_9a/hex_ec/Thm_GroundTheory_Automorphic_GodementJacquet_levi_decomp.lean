-- Prove2me | Theorems.hex_9a.hex_ec.Thm_GroundTheory_Automorphic_GodementJacquet_levi_decomp
-- name    : GroundTheory.Automorphic.GodementJacquet.levi_decomp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:49:57.694223+00:00
-- url     : https://prove2.me/theorems/9aec4d3d-e755-589b-ab03-f22a87d83d85
-- title:
--   Godement Jacquet: levi decomp
-- statement:
--   The Godement Jacquet construction uses the levi decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedLevi.lean#L118-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedLevi.lean#L118-L290

import Mathlib
import Definitions.hex_26.hex_ec.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedParabolic
import Definitions.hex_e1.hex_6e.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedLevi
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
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory GJMatrix
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}

theorem GroundTheory.Automorphic.GodementJacquet.levi_decomp {ψ : AddChar F Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) {γ : RatFunc ℂ}
    (hL : LeviFE F σ (inducedChar β) (measureM β ψ) ψ γ) {Φ : Matrix (Fin n) (Fin n) F → ℂ}
    (hΦ : IsSchwartzBruhat Φ) (w : W) {ℓ : Module.Dual ℂ W}
    (hℓ : ℓ ∈ smoothVectors (Representation.dual σ)) :
    (∃ s₁ : ℝ, ∀ s : ℂ, s₁ < s.re → ∫⁻ m, ‖leviIntegrand σ (inducedChar β)
        (fun X => ∫ u, ((‖Φ (X + unipMatrix F u)‖ : ℝ) : ℂ) ∂unipMeasure β ψ) w ℓ s m‖ₑ
          ∂measureM β ψ < ⊤) ∧
    (∃ s₁ : ℝ, ∀ s : ℂ, s.re < s₁ → ∫⁻ m, ‖leviIntegrandB σ (inducedChar β)
        (fun X => ∫ u, ((‖localMatrixFourier ψ Φ (X + unipMatrix F u)‖ : ℝ) : ℂ) ∂unipMeasure β ψ)
          w ℓ s m‖ₑ ∂measureM β ψ < ⊤) ∧
    RatFE F γ
      (fun s => ∫ m, leviIntegrand σ (inducedChar β)
        (fun X => ∫ u, Φ (X + unipMatrix F u) ∂unipMeasure β ψ) w ℓ s m ∂measureM β ψ)
      (fun s => ∫ m, leviIntegrandB σ (inducedChar β)
        (fun X => ∫ u, localMatrixFourier ψ Φ (X + unipMatrix F u) ∂unipMeasure β ψ) w ℓ s m
          ∂measureM β ψ) := by sorry
