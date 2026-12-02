-- Prove2me | Theorems.hex_b5.hex_c7.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_finite_spectrum_real_lm
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.finite_spectrum_real_lm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:52:17.321505+00:00
-- url     : https://prove2.me/theorems/b5c7fe6e-3acf-598a-af93-f8e21351db7f
-- title:
--   Alpha One Support: finite spectrum real lm
-- statement:
--   The real spectrum of a finite-dimensional linear endomorphism is finite.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportCompression.lean#L23-L29
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportCompression.lean#L23-L29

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

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.finite_spectrum_real_lm (A : L H) : Set.Finite (spectrum ℝ A) := by sorry
