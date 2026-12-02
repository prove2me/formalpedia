-- Prove2me | Theorems.hex_79.hex_99.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_coe_rpow_compress_apply
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.coe_rpow_compress_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:52:18.296924+00:00
-- url     : https://prove2.me/theorems/7999251a-ca55-59d5-8186-621b6c9b3864
-- title:
--   Alpha One Support: coe rpow compress apply
-- statement:
--   All exponent signs intertwine on the support; zero exponent keeps the identity.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportCompression.lean#L127-L132
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportCompression.lean#L127-L132

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Definitions.hex_5a.hex_ee.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportCompression
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.coe_rpow_compress_apply {A σ : L H} [Nontrivial (supportSpace σ)]
    (hA : 0 ≤ A) (hsupp : SupportLE A σ) (t : ℝ) (x : supportSpace σ) :
    (CFC.rpow (compress σ A) t x : H) = CFC.rpow A t (x : H) := by sorry
