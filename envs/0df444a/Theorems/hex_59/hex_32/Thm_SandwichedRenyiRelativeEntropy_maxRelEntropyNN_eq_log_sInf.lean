-- Prove2me | Theorems.hex_59.hex_32.Thm_SandwichedRenyiRelativeEntropy_maxRelEntropyNN_eq_log_sInf
-- name    : SandwichedRenyiRelativeEntropy.maxRelEntropyNN_eq_log_sInf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:43:40.970189+00:00
-- url     : https://prove2.me/theorems/59327693-4230-4fc3-ae73-d58a78047a8c
-- title:
--   Sandwiched Renyi Relative Entropy: max Rel Entropy NN eq log s Inf
-- statement:
--   **Order-theoretic characterization** of the max-relative entropy on the `SupportLE`
--       region: `D_∞(ρ‖σ) = log inf{λ ≥ 0 : ρ ≤ λ σ}`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/MaxRelativeEntropy/Monotonicity.lean#L374-L378
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/MaxRelativeEntropy/Monotonicity.lean#L374-L378

import Definitions.hex_c8.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Defs
import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_6f.hex_8a.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Monotonicity
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]

theorem SandwichedRenyiRelativeEntropy.maxRelEntropyNN_eq_log_sInf {ρ σ : L ℋ}
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hsupp : SupportLE ρ σ) :
    maxRelEntropyNN ρ σ = ((Real.log (sInf (maxRelSet ρ σ)) : ℝ) : EReal) := by sorry
