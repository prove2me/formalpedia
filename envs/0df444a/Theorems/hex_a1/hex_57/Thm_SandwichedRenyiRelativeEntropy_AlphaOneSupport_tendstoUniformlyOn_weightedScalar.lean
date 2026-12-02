-- Prove2me | Theorems.hex_a1.hex_57.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_tendstoUniformlyOn_weightedScalar
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.tendstoUniformlyOn_weightedScalar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:50:26.23595+00:00
-- url     : https://prove2.me/theorems/a157399a-29d6-5cc0-b17d-f993e8dbe3ec
-- title:
--   Alpha One Support: tendsto Uniformly On weighted Scalar
-- statement:
--   Compact spectral intervals give local uniform convergence as the exponent approaches one.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportResiduals.lean#L180-L190
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportResiduals.lean#L180-L190

import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction MeasureTheory
open scoped ComplexOrder NNReal Topology UniformConvergence
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.tendstoUniformlyOn_weightedScalar {S : Set ℝ} (hS : IsCompact S) :
    TendstoUniformlyOn weightedScalar (weightedScalar 1) (𝓝 1) S := by sorry
