-- Prove2me | Theorems.hex_a4.hex_e6.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_continuousAt_weightedScalar
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.continuousAt_weightedScalar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:50:12.487266+00:00
-- url     : https://prove2.me/theorems/a4e6e57d-ee40-5f5f-b277-d54bf939f5cc
-- title:
--   Alpha One Support: continuous At weighted Scalar
-- statement:
--   Zero is included: continuity follows from the globally continuous y log y.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportResiduals.lean#L166-L170
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportResiduals.lean#L166-L170

import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction MeasureTheory
open scoped ComplexOrder NNReal Topology UniformConvergence
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.continuousAt_weightedScalar {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContinuousAt (fun q : ℝ × ℝ => weightedScalar q.1 q.2) p := by sorry
