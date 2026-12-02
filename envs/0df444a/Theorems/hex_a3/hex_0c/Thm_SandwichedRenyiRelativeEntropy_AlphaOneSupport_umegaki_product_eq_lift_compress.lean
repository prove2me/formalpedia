-- Prove2me | Theorems.hex_a3.hex_0c.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_umegaki_product_eq_lift_compress
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.umegaki_product_eq_lift_compress
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:48:46.199875+00:00
-- url     : https://prove2.me/theorems/a30c3afd-0061-5805-b2bc-45605304a4f5
-- title:
--   Alpha One Support: umegaki product eq lift compress
-- statement:
--   The Umegaki logarithmic product has no contribution on the discarded kernel.
--   This is an operator identity, prior to the remaining CFC transport inside the corner.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L312-L323
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L312-L323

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

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.umegaki_product_eq_lift_compress {ρ σ : L H} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hsupp : SupportLE ρ σ) :
    ρ * (CFC.log ρ - CFC.log σ) =
      lift σ (compress σ (ρ * (CFC.log ρ - CFC.log σ))) := by sorry
