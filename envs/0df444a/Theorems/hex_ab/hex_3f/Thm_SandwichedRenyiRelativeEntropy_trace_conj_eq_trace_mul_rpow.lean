-- Prove2me | Theorems.hex_ab.hex_3f.Thm_SandwichedRenyiRelativeEntropy_trace_conj_eq_trace_mul_rpow
-- name    : SandwichedRenyiRelativeEntropy.trace_conj_eq_trace_mul_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:44:59.882155+00:00
-- url     : https://prove2.me/theorems/ab3f83e2-ce31-5a8e-8742-b72e8f3d3bfb
-- title:
--   Sandwiched Renyi Relative Entropy: trace conj eq trace mul rpow
-- statement:
--   **Cyclicity** identifying `Tr(ρ σ^{(1−α)/α})` with the trace of the inner operator
--       `K(α) = σ^{(1−α)/(2α)} ρ σ^{(1−α)/(2α)}` of `sandwichedQuasi`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/Umegaki/AlphaOneLinear.lean#L165-L178
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/Umegaki/AlphaOneLinear.lean#L165-L178

import Definitions.hex_de.hex_0a.Def_Quantum_QuantumEntropy_SandwichedRenyiNonNeg
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_e5.hex_4e.Def_Quantum_QuantumMechanics_BridgeCertificates
import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ]

theorem SandwichedRenyiRelativeEntropy.trace_conj_eq_trace_mul_rpow {ρ σ : B ℋ}
    (hσ : σ ∈ pdSet (ℋ := ℋ)) (α : ℝ) :
    Tr ((ρ * CFC.rpow σ ((1 - α) / α) : B ℋ) : L ℋ) =
      Tr ((CFC.rpow σ ((1 - α) / (2 * α)) * ρ *
          CFC.rpow σ ((1 - α) / (2 * α)) : B ℋ) : L ℋ) := by sorry
