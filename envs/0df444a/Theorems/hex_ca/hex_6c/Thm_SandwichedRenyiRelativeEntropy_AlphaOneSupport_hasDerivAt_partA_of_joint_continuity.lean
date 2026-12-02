-- Prove2me | Theorems.hex_ca.hex_6c.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_hasDerivAt_partA_of_joint_continuity
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.hasDerivAt_partA_of_joint_continuity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:50:12.447503+00:00
-- url     : https://prove2.me/theorems/ca6ced65-e77b-5c75-854d-e8fa2906c6a2
-- title:
--   Alpha One Support: has Deriv At part A of joint continuity
-- statement:
--   The Part A derivative under the explicit joint-continuity hypothesis.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportResiduals.lean#L259-L298
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportResiduals.lean#L259-L298

import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction MeasureTheory
open scoped ComplexOrder NNReal Topology UniformConvergence
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.hasDerivAt_partA_of_joint_continuity {ρ σ : B H} (hρ : 0 ≤ ρ) (hσ : σ ∈ pdSet)
    (hjoint : ContinuousAt (fun p : ℝ × ℝ =>
      (Tr ((CFC.rpow (CFC.rpow σ ((1 - p.1) / (2 * p.1)) * ρ *
        CFC.rpow σ ((1 - p.1) / (2 * p.1))) p.2 *
        CFC.log (CFC.rpow σ ((1 - p.1) / (2 * p.1)) * ρ *
          CFC.rpow σ ((1 - p.1) / (2 * p.1))) : B H) : L H)).re) (1, 1)) :
    HasDerivAt (fun α =>
      (sandwichedQuasi α (ρ : L H) (σ : L H)).re -
        (Tr ((ρ * CFC.rpow σ ((1 - α) / α) : B H) : L H)).re)
      (Tr ((ρ * CFC.log ρ : B H) : L H)).re 1 := by sorry
