-- Prove2me | Theorems.hex_9d.hex_06.Thm_GroundTheory_Automorphic_GodementJacquet_integral_eq_zero_of_cuspidal
-- name    : GroundTheory.Automorphic.GodementJacquet.integral_eq_zero_of_cuspidal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:41:49.290208+00:00
-- url     : https://prove2.me/theorems/9d06fb31-7a7b-51e4-9b71-61c802ed4149
-- title:
--   Godement Jacquet: integral eq zero of cuspidal
-- statement:
--   The Godement Jacquet construction uses the integral eq zero of cuspidal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZetaConv.lean#L21-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZetaConv.lean#L21-L63

import Mathlib
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Definitions.hex_80.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaConv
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
open Matrix GLnLocal Parabolic MeasureTheory
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
  [MeasurableSpace (levi F n β)] [BorelSpace (levi F n β)]

theorem GroundTheory.Automorphic.GodementJacquet.integral_eq_zero_of_cuspidal (hc : IsCuspidal σ) (μ : Measure (levi F n β))
    [μ.IsHaarMeasure] {i₀ j₀ : Fin n} (hij : β i₀ = β j₀) (hne : i₀ ≠ j₀)
    (ℓ : Module.Dual ℂ W) {G : levi F n β → ℂ}
    (hG : ∀ m u : levi F n β, (u : GL (Fin n) F) ∈ unipotentRadical F n (splitFun {i₀}) →
      G (m * u) = G m)
    (hint : ∀ w' : W, Integrable (fun m => G m * ℓ (σ m w')) μ) (w : W) :
    ∫ m, G m * ℓ (σ m w) ∂μ = 0 := by sorry
