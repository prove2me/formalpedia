-- Prove2me | Theorems.hex_66.hex_33.Thm_QuantumChannel_basisPiTensorLinearIsometryEquiv_apply
-- name    : QuantumChannel.basisPiTensorLinearIsometryEquiv_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:38:03.370102+00:00
-- url     : https://prove2.me/theorems/66338b0b-e1f3-5868-abd3-7d25be9f1135
-- title:
--   Quantum Channel: basis Pi Tensor Linear Isometry Equiv apply
-- statement:
--   The Quantum Channel construction uses the basis Pi Tensor Linear Isometry Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/TensorModel.lean#L85-L89
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/TensorModel.lean#L85-L89

import Definitions.hex_3e.hex_24.Def_Quantum_QuantumMechanics_Channel_AmplificationCore
import Definitions.hex_41.hex_6a.Def_Quantum_QuantumMechanics_Channel_TensorModel
set_option autoImplicit true
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem QuantumChannel.basisPiTensorLinearIsometryEquiv_apply
    (n : ℕ) (b : OrthonormalBasis (Fin n) ℂ ℋ₁) (x : DS n ℋ₂) :
    basisPiTensorLinearIsometryEquiv (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂) n b x =
      ∑ i, dsProj n ℋ₂ i x ⊗ₜ[ℂ] b i := by sorry
