-- Prove2me | Theorems.hex_d8.hex_f1.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_quasi_derivative_psd_pd_of_joint_continuity
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.quasi_derivative_psd_pd_of_joint_continuity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:50:36.25191+00:00
-- url     : https://prove2.me/theorems/d8f19992-6ee8-507d-8292-025cf249d66c
-- title:
--   Alpha One Support: quasi derivative psd pd of joint continuity
-- statement:
--   The quasi-entropy derivative under joint continuity, using the Part B integral identity.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportResiduals.lean#L301-L335
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportResiduals.lean#L301-L335

import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction MeasureTheory
open scoped ComplexOrder NNReal Topology UniformConvergence
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.quasi_derivative_psd_pd_of_joint_continuity {ρ σ : L H} (hρ : 0 ≤ ρ)
    (hσ : σ ∈ pdSetLM)
    (hjoint : ContinuousAt (fun p : ℝ × ℝ =>
      (Tr ((CFC.rpow
        (CFC.rpow σ.toContinuousLinearMap ((1 - p.1) / (2 * p.1)) *
          ρ.toContinuousLinearMap *
          CFC.rpow σ.toContinuousLinearMap ((1 - p.1) / (2 * p.1))) p.2 *
        CFC.log (CFC.rpow σ.toContinuousLinearMap ((1 - p.1) / (2 * p.1)) *
          ρ.toContinuousLinearMap *
          CFC.rpow σ.toContinuousLinearMap ((1 - p.1) / (2 * p.1))) : B H) : L H)).re)
      (1, 1)) :
    HasDerivAt (fun α => (sandwichedQuasi α ρ σ).re)
      (Tr (ρ * (CFC.log ρ - CFC.log σ))).re 1 := by sorry
