-- Prove2me | Theorems.hex_6e.hex_50.Thm_QuantumChannel_basisPiTensorLinearIsometryEquiv_dsIncl
-- name    : QuantumChannel.basisPiTensorLinearIsometryEquiv_dsIncl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:38:04.227266+00:00
-- url     : https://prove2.me/theorems/6e502085-6f0d-5213-aa43-8b62185fba13
-- title:
--   Quantum Channel: basis Pi Tensor Linear Isometry Equiv ds Incl
-- statement:
--   The Quantum Channel construction uses the basis Pi Tensor Linear Isometry Equiv ds Incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/TensorModel.lean#L91-L95
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/TensorModel.lean#L91-L95

import Definitions.hex_3e.hex_24.Def_Quantum_QuantumMechanics_Channel_AmplificationCore
import Definitions.hex_41.hex_6a.Def_Quantum_QuantumMechanics_Channel_TensorModel
set_option autoImplicit true
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem QuantumChannel.basisPiTensorLinearIsometryEquiv_dsIncl
    (n : ℕ) (b : OrthonormalBasis (Fin n) ℂ ℋ₁) (i : Fin n) (x : ℋ₂) :
    basisPiTensorLinearIsometryEquiv (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂) n b (dsIncl n ℋ₂ i x) =
      x ⊗ₜ[ℂ] b i := by sorry
