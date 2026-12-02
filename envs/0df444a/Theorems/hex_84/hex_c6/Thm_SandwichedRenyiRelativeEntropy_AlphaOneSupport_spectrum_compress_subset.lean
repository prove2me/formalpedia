-- Prove2me | Theorems.hex_84.hex_c6.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_spectrum_compress_subset
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.spectrum_compress_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:52:17.982703+00:00
-- url     : https://prove2.me/theorems/84c69dde-b8e0-5971-a9f4-4dbef92f2d2c
-- title:
--   Alpha One Support: spectrum compress subset
-- statement:
--   Eigenvectors of the compressed linear map lift to ambient eigenvectors.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportCompression.lean#L73-L86
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportCompression.lean#L73-L86

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Definitions.hex_5a.hex_ee.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportCompression
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.spectrum_compress_subset {A σ : L H} [Nontrivial (supportSpace σ)]
    (hA : 0 ≤ A) (hsupp : SupportLE A σ) :
    spectrum ℝ (compress σ A) ⊆ spectrum ℝ A := by sorry
