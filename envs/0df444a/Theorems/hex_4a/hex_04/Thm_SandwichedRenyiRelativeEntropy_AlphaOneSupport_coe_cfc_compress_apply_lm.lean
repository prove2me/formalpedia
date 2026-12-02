-- Prove2me | Theorems.hex_4a.hex_04.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_coe_cfc_compress_apply_lm
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.coe_cfc_compress_apply_lm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:52:17.727611+00:00
-- url     : https://prove2.me/theorems/4a04c99d-85f7-571a-b8e4-37396b7b7f11
-- title:
--   Alpha One Support: coe cfc compress apply lm
-- statement:
--   Both LM expressions reduce to one polynomial on the ambient finite spectrum.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportCompression.lean#L113-L124
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportCompression.lean#L113-L124

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Definitions.hex_5a.hex_ee.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportCompression
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.coe_cfc_compress_apply_lm {A σ : L H} [Nontrivial (supportSpace σ)]
    (hA : 0 ≤ A) (hsupp : SupportLE A σ) (f : ℝ → ℝ) (x : supportSpace σ) :
    (cfc f (compress σ A) x : H) = cfc f A (x : H) := by sorry
