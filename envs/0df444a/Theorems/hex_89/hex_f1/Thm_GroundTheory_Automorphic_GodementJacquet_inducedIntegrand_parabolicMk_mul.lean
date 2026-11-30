-- Prove2me | Theorems.hex_89.hex_f1.Thm_GroundTheory_Automorphic_GodementJacquet_inducedIntegrand_parabolicMk_mul
-- name    : GroundTheory.Automorphic.GodementJacquet.inducedIntegrand_parabolicMk_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:03:15.024844+00:00
-- url     : https://prove2.me/theorems/89f14b17-5d8c-50cb-b436-dc7aaa11930f
-- title:
--   Godement Jacquet: induced Integrand parabolic Mk mul
-- statement:
--   The Godement Jacquet construction uses the induced Integrand parabolic Mk mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJInducedZeta.lean#L267-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJInducedZeta.lean#L267-L279

import Mathlib
import Definitions.hex_35.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJParabolicFubini
import Definitions.hex_54.hex_e0.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZeta
import Definitions.hex_9f.hex_93.Def_GroundTheory_AutomorphicForms_HaarCosets
import Definitions.hex_9f.hex_9f.Def_GroundTheory_AutomorphicForms_GL2_GJInducedZeta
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
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory Polynomial ValuativeRel Topology
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}

theorem GroundTheory.Automorphic.GodementJacquet.inducedIntegrand_parabolicMk_mul {Φ : Matrix (Fin n) (Fin n) F → ℂ}
    {φ : GL (Fin n) F → W} (hφ : φ ∈ parabolicIndSpace F n β σ) (ℓ : Module.Dual ℂ W) (s : ℂ)
    {y : GL (Fin n) F} (hy : y ∈ integralGL F n) (m : levi F n β)
    (u : UnipotentIndex n β → F) :
    inducedIntegrand Φ φ ℓ s (((parabolicMk β m u : blockUpper F n β) : GL (Fin n) F) * y) =
      Φ ((((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) + unipMatrix F u) *
          (y : Matrix (Fin n) (Fin n) F)) *
        (detPow (m : GL (Fin n) F) s * (sqrtModular F n β (leviIncl m) * ℓ (σ m (φ y)))) := by sorry
