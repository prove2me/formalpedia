-- Prove2me | Theorems.hex_aa.hex_01.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_cfc_weightedScalar_eq
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.cfc_weightedScalar_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:50:28.70405+00:00
-- url     : https://prove2.me/theorems/aa015c16-a8de-5a2d-8db1-4f968efe9a9d
-- title:
--   Alpha One Support: cfc weighted Scalar eq
-- statement:
--   Weighted logarithm is one CFC; log itself need not be continuous.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportResiduals.lean#L194-L203
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportResiduals.lean#L194-L203

import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction MeasureTheory
open scoped ComplexOrder NNReal Topology UniformConvergence
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
omit [Nontrivial H]

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.cfc_weightedScalar_eq {K : B H} (hK : 0 ≤ K) {s : ℝ} (hs : 0 < s) :
    cfc (weightedScalar s) K = CFC.rpow K s * CFC.log K := by sorry
