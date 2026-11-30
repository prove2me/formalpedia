-- Prove2me | Theorems.hex_4e.hex_b5.Thm_GroundTheory_Automorphic_GodementJacquet_coeffIntegrand_blockUnif_mul
-- name    : GroundTheory.Automorphic.GodementJacquet.coeffIntegrand_blockUnif_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:41:10.7647+00:00
-- url     : https://prove2.me/theorems/4eb51a6a-0797-5b03-8576-ce911d115e41
-- title:
--   Godement Jacquet: coeff Integrand block Unif mul
-- statement:
--   The Godement Jacquet construction uses the coeff Integrand block Unif mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZetaConv.lean#L84-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZetaConv.lean#L84-L92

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

theorem GroundTheory.Automorphic.GodementJacquet.coeffIntegrand_blockUnif_mul {ω : Set.range β → ℂ}
    (hω : ∀ b v, σ (blockUnif F b) v = ω b • v) (θ : levi F n β →* ℝ≥0) (w : W)
    (ℓ : Module.Dual ℂ W) (s : ℂ) (b : Set.range β) (m : levi F n β) :
    coeffIntegrand σ θ w ℓ s (blockUnif F b * m) =
      ((θ (blockUnif F b) : ℂ) * ω b * qs F s ^ blockSize β b) * coeffIntegrand σ θ w ℓ s m := by sorry
