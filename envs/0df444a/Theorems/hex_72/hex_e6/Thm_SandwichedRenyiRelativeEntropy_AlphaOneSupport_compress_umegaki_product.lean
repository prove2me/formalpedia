-- Prove2me | Theorems.hex_72.hex_e6.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_compress_umegaki_product
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.compress_umegaki_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:52:38.061155+00:00
-- url     : https://prove2.me/theorems/72e6134a-68a3-592d-99c8-ef744901f33c
-- title:
--   Alpha One Support: compress umegaki product
-- statement:
--   Compression of the logarithmic product is the logarithmic product in the corner.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportCompression.lean#L151-L162
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportCompression.lean#L151-L162

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Definitions.hex_5a.hex_ee.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportCompression
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.compress_umegaki_product {ρ σ : L H} [Nontrivial (supportSpace σ)]
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hsupp : SupportLE ρ σ) :
    compress σ (ρ * (CFC.log ρ - CFC.log σ)) =
      compress σ ρ * (CFC.log (compress σ ρ) - CFC.log (compress σ σ)) := by sorry
