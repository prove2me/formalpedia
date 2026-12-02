-- Prove2me | Theorems.hex_88.hex_0a.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_coe_compress_apply
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.coe_compress_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:48:02.689242+00:00
-- url     : https://prove2.me/theorems/880a38b9-1fd5-5482-9250-f0e3ee7e79aa
-- title:
--   Alpha One Support: coe compress apply
-- statement:
--   Applying a compression agrees with the original operator on the support.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L201-L203
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L201-L203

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

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.coe_compress_apply {ρ σ : L H} (hρ : 0 ≤ ρ) (hsupp : SupportLE ρ σ)
    (x : supportSpace σ) : (compress σ ρ x : H) = ρ x := by sorry
