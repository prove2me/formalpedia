-- Prove2me | Theorems.hex_6d.hex_fb.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_weightedScalar_eq
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.weightedScalar_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:50:11.446273+00:00
-- url     : https://prove2.me/theorems/6dfb5104-3c60-57e5-8111-72e67907786f
-- title:
--   Alpha One Support: weighted Scalar eq
-- statement:
--   The Alpha One Support construction uses the weighted Scalar eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportResiduals.lean#L155-L163
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportResiduals.lean#L155-L163

import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction MeasureTheory
open scoped ComplexOrder NNReal Topology UniformConvergence
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.weightedScalar_eq {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) :
    weightedScalar s x = x ^ s * Real.log x := by sorry
