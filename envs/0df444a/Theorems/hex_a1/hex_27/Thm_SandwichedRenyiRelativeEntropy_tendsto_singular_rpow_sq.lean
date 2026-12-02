-- Prove2me | Theorems.hex_a1.hex_27.Thm_SandwichedRenyiRelativeEntropy_tendsto_singular_rpow_sq
-- name    : SandwichedRenyiRelativeEntropy.tendsto_singular_rpow_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:38:44.383747+00:00
-- url     : https://prove2.me/theorems/a1278b89-8262-5b50-b7b3-934ba662cde6
-- title:
--   Sandwiched Renyi Relative Entropy: tendsto singular rpow sq
-- statement:
--   If a positive eigenvalue path is bounded below by `t * cσ`, then its
--   singular rpow-square contribution is squeezed to zero.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/NonNeg/ContinuityCore.lean#L317-L366
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/NonNeg/ContinuityCore.lean#L317-L366

import Definitions.hex_3a.hex_0a.Def_Quantum_QuantumEntropy_Common_TraceNonnegativeLinear
import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
import Definitions.hex_1a.hex_9b.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Approximation
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_21.hex_fd.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_ContinuityCore
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u

theorem SandwichedRenyiRelativeEntropy.tendsto_singular_rpow_sq
    {β γ cσ cρ : ℝ}
    (h2β : 2 * β ≤ 0)
    (hγ : 1 + 2 * β = γ)
    (hγpos : 0 < γ)
    (hcσ : 0 < cσ)
    (hcρ : 0 ≤ cρ)
    (ν : ℝ → ℝ)
    (hν :
      ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0),
        t * cσ ≤ ν t) :
    Filter.Tendsto
      (fun t : ℝ =>
        (((t * cρ * ((ν t) ^ β) ^ 2 : ℝ)) : ℂ))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by sorry
