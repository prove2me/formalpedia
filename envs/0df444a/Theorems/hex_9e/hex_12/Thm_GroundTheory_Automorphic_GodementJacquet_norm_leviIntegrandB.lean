-- Prove2me | Theorems.hex_9e.hex_12.Thm_GroundTheory_Automorphic_GodementJacquet_norm_leviIntegrandB
-- name    : GroundTheory.Automorphic.GodementJacquet.norm_leviIntegrandB
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:49:58.682136+00:00
-- url     : https://prove2.me/theorems/9e12c457-036b-5e88-a698-4c82d7995e34
-- title:
--   Godement Jacquet: norm levi Integrand B
-- statement:
--   The Godement Jacquet construction uses the norm levi Integrand B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedLevi.lean#L102-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedLevi.lean#L102-L107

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
omit [MeasurableSpace F] [BorelSpace F]

theorem GroundTheory.Automorphic.GodementJacquet.norm_leviIntegrandB (κ : levi F n β →* ℝ≥0) (Ψ : Matrix (Fin n) (Fin n) F → ℂ) (w : W)
    (ℓ : Module.Dual ℂ W) (s : ℂ) (m : levi F n β) :
    ‖leviIntegrandB σ κ Ψ w ℓ s m‖ = ‖Ψ ((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)‖ *
      ‖((((κ m)⁻¹ * leviModulus β m : ℝ≥0)) : ℂ) * detPow (m : GL (Fin n) F) (-s) * ℓ (σ m⁻¹ w)‖ := by sorry
