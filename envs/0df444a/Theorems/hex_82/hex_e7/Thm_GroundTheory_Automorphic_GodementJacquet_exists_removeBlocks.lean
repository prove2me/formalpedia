-- Prove2me | Theorems.hex_82.hex_e7.Thm_GroundTheory_Automorphic_GodementJacquet_exists_removeBlocks
-- name    : GroundTheory.Automorphic.GodementJacquet.exists_removeBlocks
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:51:14.587736+00:00
-- url     : https://prove2.me/theorems/82e70456-069a-5241-8e44-dffabd18e0d4
-- title:
--   Godement Jacquet: exists remove Blocks
-- statement:
--   The Godement Jacquet construction uses the exists remove Blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZeta.lean#L291-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZeta.lean#L291-L326

import Mathlib
import Definitions.hex_80.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaConv
import Definitions.hex_54.hex_e0.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Polynomial ValuativeRel
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
  [MeasurableSpace (levi F n β)] [BorelSpace (levi F n β)]

theorem GroundTheory.Automorphic.GodementJacquet.exists_removeBlocks (hσ : IsSmooth σ) (θ : levi F n β →* ℝ≥0) (hθ : Continuous θ)
    (μ : Measure (levi F n β)) [μ.IsHaarMeasure] {ω : Set.range β → ℂ}
    (hω : ∀ b v, σ (blockUnif F b) v = ω b • v) (w : W) (ℓ : Module.Dual ℂ W) {s₀ : ℝ}
    (hconv : ∀ s : ℂ, s₀ < s.re → ∀ k : Set.range β → ℤ,
      ∫⁻ m, {m : levi F n β | ∀ b, k b ≤ blockOrd F b m}.indicator
        (fun m => ‖coeffIntegrand σ θ w ℓ s m‖ₑ) m ∂μ < ⊤)
    {Ψ : Matrix (Fin n) (Fin n) F → ℂ} (hΨ : IsLeviSchwartz β Ψ) (S : Finset (Set.range β)) :
    ∃ Ψ' : Matrix (Fin n) (Fin n) F → ℂ, IsLeviSchwartz β Ψ' ∧
      (∀ b ∈ S, ∃ t : ℤ, ∀ X : Matrix (Fin n) (Fin n) F, (∀ i j, β i ≠ β j → X i j = 0) →
        BlockSmall b t X → Ψ' X = 0) ∧
      ∀ s : ℂ, s₀ < s.re → ∫ m, leviIntegrand σ θ Ψ' w ℓ s m ∂μ =
        (∏ b ∈ S, (1 - (θ (blockUnif F b) : ℂ) * ω b * qs F s ^ blockSize β b)) *
          ∫ m, leviIntegrand σ θ Ψ w ℓ s m ∂μ := by sorry
