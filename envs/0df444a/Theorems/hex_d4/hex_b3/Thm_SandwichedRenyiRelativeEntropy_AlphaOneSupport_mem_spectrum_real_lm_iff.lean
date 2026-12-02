-- Prove2me | Theorems.hex_d4.hex_b3.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_mem_spectrum_real_lm_iff
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.mem_spectrum_real_lm_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:52:16.970826+00:00
-- url     : https://prove2.me/theorems/d4b3c13b-ff40-5215-b3ff-db99148d58e0
-- title:
--   Alpha One Support: mem spectrum real lm iff
-- statement:
--   Real spectral membership for linear endomorphisms.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportCompression.lean#L12-L19
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportCompression.lean#L12-L19

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Definitions.hex_5a.hex_ee.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportCompression
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit
omit [Nontrivial H]

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.mem_spectrum_real_lm_iff {A : L H} {r : ℝ} :
    r ∈ spectrum ℝ A ↔ (r : ℂ) ∈ spectrum ℂ A := by sorry
