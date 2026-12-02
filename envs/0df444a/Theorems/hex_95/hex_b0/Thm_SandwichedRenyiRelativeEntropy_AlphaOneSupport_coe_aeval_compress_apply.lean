-- Prove2me | Theorems.hex_95.hex_b0.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_coe_aeval_compress_apply
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.coe_aeval_compress_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:52:17.595666+00:00
-- url     : https://prove2.me/theorems/95b05c9a-7d86-53b6-83cc-08ba7778d65f
-- title:
--   Alpha One Support: coe aeval compress apply
-- statement:
--   Polynomial evaluations intertwine the support inclusion, by an eigenbasis.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportCompression.lean#L89-L110
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportCompression.lean#L89-L110

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Definitions.hex_5a.hex_ee.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportCompression
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.coe_aeval_compress_apply {A σ : L H} [Nontrivial (supportSpace σ)]
    (hA : 0 ≤ A) (hsupp : SupportLE A σ) (q : Polynomial ℝ) (x : supportSpace σ) :
    (Polynomial.aeval (compress σ A) q x : H) = Polynomial.aeval A q (x : H) := by sorry
