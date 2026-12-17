-- Prove2me | Theorems.hex_4d.hex_66.Thm_GlobalTheory_RingChain_modIso_tensor_mod
-- name    : GlobalTheory.RingChain.modIso_tensor_mod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:58:57.015868+00:00
-- url     : https://prove2.me/theorems/4d66054b-7556-58ba-8070-7a4037f28c97
-- title:
--   Ring Chain: mod Iso tensor mod
-- statement:
--   The Ring Chain construction uses the mod Iso tensor mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseChangeNakayamaApproximation.lean#L12-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseChangeNakayamaApproximation.lean#L12-L92

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_82.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeNakayamaApproximation
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RingChain
open scoped TensorProduct Pointwise ChangeOfRings
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RingChain

theorem GlobalTheory.RingChain.modIso_tensor_mod : ∀ (A R : Type) [CommRing A] [CommRing R] [Algebra A R] (a : A) (g : R), algebraMap A R a = g →
    ModIso R a → ∀ (M M' : Type) [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module R M']
    (e : R ⊗[A] M ≃ₗ[R] M'), (∀ z : M', ∃ y : M, z - e (1 ⊗ₜ y) ∈ g • (⊤ : Submodule R M')) ∧
      ∀ y : M, e (1 ⊗ₜ y) ∈ g • (⊤ : Submodule R M') → y ∈ a • (⊤ : Submodule A M) := by sorry
