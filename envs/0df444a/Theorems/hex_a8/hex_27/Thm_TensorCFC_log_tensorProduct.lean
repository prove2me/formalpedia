-- Prove2me | Theorems.hex_a8.hex_27.Thm_TensorCFC_log_tensorProduct
-- name    : TensorCFC.log_tensorProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T03:51:30.802253+00:00
-- url     : https://prove2.me/theorems/a827fedb-ef87-5856-88dd-7e95dce1998f
-- title:
--   Tensor CFC: log tensor Product
-- statement:
--   **Logarithm of a tensor product**: for positive-definite `A`, `B`,
--   `log (A ⊗ B) = log A ⊗ 1 + 1 ⊗ log B`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/TensorLog.lean#L34-L144
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/TensorLog.lean#L34-L144

import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_7e.hex_79.Def_Quantum_QuantumEntropy_UmegakiDPI_NonNegLift
import Definitions.hex_6d.hex_e5.Def_Quantum_QuantumEntropy_VonNeumann_TensorLog
set_option autoImplicit true
open TensorCFC
open QuantumState QuantumChannel TensorProduct
open GeneralizedPerspectiveFunction SandwichedRenyiRelativeEntropy
universe u v
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]

theorem TensorCFC.log_tensorProduct [Nontrivial ℋ₁] [Nontrivial ℋ₂]
    (A : ℋ₁ →L[ℂ] ℋ₁) (B : ℋ₂ →L[ℂ] ℋ₂)
    (hA : A ∈ pdSet) (hB : B ∈ pdSet) :
    CFC.log
        (TensorProduct.map (A : L ℋ₁) (B : L ℋ₂) :
          L (ℋ₁ ⊗[ℂ] ℋ₂)).toContinuousLinearMap =
      (TensorProduct.map ((CFC.log A : ℋ₁ →L[ℂ] ℋ₁) : L ℋ₁) (1 : L ℋ₂) :
          L (ℋ₁ ⊗[ℂ] ℋ₂)).toContinuousLinearMap +
        (TensorProduct.map (1 : L ℋ₁) ((CFC.log B : ℋ₂ →L[ℂ] ℋ₂) : L ℋ₂) :
          L (ℋ₁ ⊗[ℂ] ℋ₂)).toContinuousLinearMap := by sorry
