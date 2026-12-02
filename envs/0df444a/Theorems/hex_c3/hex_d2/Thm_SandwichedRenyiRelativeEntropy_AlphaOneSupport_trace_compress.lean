-- Prove2me | Theorems.hex_c3.hex_d2.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_trace_compress
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.trace_compress
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:48:35.608242+00:00
-- url     : https://prove2.me/theorems/c3d2d94c-0b94-5e6c-8f4f-ed99787a95b6
-- title:
--   Alpha One Support: trace compress
-- statement:
--   The trace of a supported PSD input agrees with its actual support compression.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L296-L298
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L296-L298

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

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.trace_compress {ρ σ : L H} (hρ : 0 ≤ ρ) (hsupp : SupportLE ρ σ) :
    Tr (compress σ ρ) = Tr ρ := by sorry
