-- Prove2me | Theorems.hex_74.hex_ff.Thm_VonNeumann_umegakiNorm_state_tensor
-- name    : VonNeumann.umegakiNorm_state_tensor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T03:52:02.871152+00:00
-- url     : https://prove2.me/theorems/74ff4680-9b19-5775-88c1-0c1326651be6
-- title:
--   Von Neumann: umegaki Norm state tensor
-- statement:
--   **Entropy expansion of the Umegaki relative entropy against a tensor
--   second argument**: for a state `ρ` and positive-definite
--   `σ₁, σ₂`,
--   `D(ρ ‖ σ₁ ⊗ σ₂) = -S(ρ) - Re Tr(ρ₁ log σ₁) - Re Tr(ρ₂ log σ₂)`,
--   with `ρ₁, ρ₂` the marginals of `ρ`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/StateTensor.lean#L152-L197
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/StateTensor.lean#L152-L197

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

theorem VonNeumann.umegakiNorm_state_tensor (ρ : L (ℋ₁ ⊗[ℂ] ℋ₂)) (σ₁ : L ℋ₁) (σ₂ : L ℋ₂)
    (hσ₁ : σ₁ ∈ pdSetLM) (hσ₂ : σ₂ ∈ pdSetLM)
    (hTr : Tr ρ = 1) :
    umegakiNorm ρ (TensorProduct.map σ₁ σ₂) =
      -vonNeumannEntropy ρ
        - (Tr (QuantumChannel.traceOutRight ρ *
          ((CFC.log σ₁.toContinuousLinearMap : B ℋ₁) : L ℋ₁))).re
        - (Tr (QuantumChannel.traceOutLeft ρ *
          ((CFC.log σ₂.toContinuousLinearMap : B ℋ₂) : L ℋ₂))).re := by sorry
