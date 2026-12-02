-- Prove2me | Theorems.hex_70.hex_4e.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_nn_eq_real_of_support
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.nn_eq_real_of_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:48:01.784413+00:00
-- url     : https://prove2.me/theorems/704eb5d8-c22c-5f15-86d1-1dc15477e44f
-- title:
--   Alpha One Support: nn eq real of support
-- statement:
--   The NN/EReal and real-valued branches agree for all positive exponents on this domain.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L132-L137
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L132-L137

import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.nn_eq_real_of_support {ρ σ : L H} (hρ : 0 ≤ ρ) (hρ0 : ρ ≠ 0)
    (hσ : 0 ≤ σ) (hsupp : SupportLE ρ σ) {α : ℝ} (hα : 0 < α) :
    sandwichedRenyiDivNN α ρ σ = (sandwichedRenyiDiv α ρ σ : EReal) := by sorry
