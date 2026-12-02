-- Prove2me | Theorems.hex_a2.hex_ee.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_compression_domain
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.compression_domain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:48:30.83158+00:00
-- url     : https://prove2.me/theorems/a2eed86d-1acd-5e08-942c-75537131a815
-- title:
--   Alpha One Support: compression domain
-- statement:
--   The sigma corner is nontrivial and PD; rho stays nonzero PSD.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L240-L267
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L240-L267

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
attribute [local instance] subspaceQudit

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.compression_domain {ρ σ : L H} (hρ : 0 ≤ ρ) (hρ0 : ρ ≠ 0)
    (hσ : 0 ≤ σ) (hsupp : SupportLE ρ σ) :
    ∃ hS : Nontrivial (supportSpace σ),
      letI := hS
      0 ≤ compress σ ρ ∧ compress σ ρ ≠ 0 ∧ compress σ σ ∈ pdSetLM := by sorry
