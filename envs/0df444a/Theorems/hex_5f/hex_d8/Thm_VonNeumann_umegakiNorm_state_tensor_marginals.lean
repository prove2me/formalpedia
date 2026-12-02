-- Prove2me | Theorems.hex_5f.hex_d8.Thm_VonNeumann_umegakiNorm_state_tensor_marginals
-- name    : VonNeumann.umegakiNorm_state_tensor_marginals
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T03:51:59.464256+00:00
-- url     : https://prove2.me/theorems/5fd8dde2-3e57-5b72-8e1e-c0965be59536
-- title:
--   Von Neumann: umegaki Norm state tensor marginals
-- statement:
--   **Mutual-information form** of the entropy expansion: for a state `ρ`
--   whose marginals are positive definite,
--   `D(ρ ‖ ρ₁ ⊗ ρ₂) = S(ρ₁) + S(ρ₂) - S(ρ)`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/StateTensor.lean#L202-L216
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/StateTensor.lean#L202-L216

import Definitions.hex_94.hex_46.Def_Quantum_QuantumEntropy_VonNeumann_Basic
import Definitions.hex_6d.hex_e5.Def_Quantum_QuantumEntropy_VonNeumann_TensorLog
import Definitions.hex_b7.hex_8d.Def_Quantum_QuantumEntropy_HaarUnitaryMeasureCore
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_85.hex_b4.Def_Quantum_QuantumEntropy_VonNeumann_StateTensor
set_option autoImplicit true
open VonNeumann
open QuantumState QuantumChannel TensorProduct
open GeneralizedPerspectiveFunction SandwichedRenyiRelativeEntropy
universe u v
variable {ℋ₁ ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂]
variable [Nontrivial ℋ₁] [Nontrivial ℋ₂]

theorem VonNeumann.umegakiNorm_state_tensor_marginals (ρ : L (ℋ₁ ⊗[ℂ] ℋ₂))
    (h₁ : QuantumChannel.traceOutRight ρ ∈ pdSetLM)
    (h₂ : QuantumChannel.traceOutLeft ρ ∈ pdSetLM)
    (hTr : Tr ρ = 1) :
    umegakiNorm ρ
        (TensorProduct.map (QuantumChannel.traceOutRight ρ)
          (QuantumChannel.traceOutLeft ρ)) =
      vonNeumannEntropy (QuantumChannel.traceOutRight ρ) +
        vonNeumannEntropy (QuantumChannel.traceOutLeft ρ) -
          vonNeumannEntropy ρ := by sorry
