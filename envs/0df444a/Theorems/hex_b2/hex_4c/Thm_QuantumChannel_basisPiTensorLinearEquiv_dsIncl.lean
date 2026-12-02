-- Prove2me | Theorems.hex_b2.hex_4c.Thm_QuantumChannel_basisPiTensorLinearEquiv_dsIncl
-- name    : QuantumChannel.basisPiTensorLinearEquiv_dsIncl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:37:57.575686+00:00
-- url     : https://prove2.me/theorems/b24c2f59-171e-5eb1-8fb4-5b89f4a28909
-- title:
--   Quantum Channel: basis Pi Tensor Linear Equiv ds Incl
-- statement:
--   The Quantum Channel construction uses the basis Pi Tensor Linear Equiv ds Incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/TensorModel.lean#L45-L55
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/TensorModel.lean#L45-L55

import Definitions.hex_3e.hex_24.Def_Quantum_QuantumMechanics_Channel_AmplificationCore
import Definitions.hex_41.hex_6a.Def_Quantum_QuantumMechanics_Channel_TensorModel
set_option autoImplicit true
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem QuantumChannel.basisPiTensorLinearEquiv_dsIncl
    (n : ℕ) (b : OrthonormalBasis (Fin n) ℂ ℋ₁) (i : Fin n) (x : ℋ₂) :
    basisPiTensorLinearEquiv (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂) n b (dsIncl n ℋ₂ i x) =
      x ⊗ₜ[ℂ] b i := by sorry
