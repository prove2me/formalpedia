-- Prove2me | Theorems.hex_cf.hex_aa.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_lift_compress
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.lift_compress
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:48:02.872165+00:00
-- url     : https://prove2.me/theorems/cfaad30e-c1f6-505c-9923-815e3a2aa9fe
-- title:
--   Alpha One Support: lift compress
-- statement:
--   Exact recovery by extension by zero from the support corner.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L215-L220
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L215-L220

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

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.lift_compress {ρ σ : L H} (hρ : 0 ≤ ρ) (hsupp : SupportLE ρ σ) :
    lift σ (compress σ ρ) = ρ := by sorry
