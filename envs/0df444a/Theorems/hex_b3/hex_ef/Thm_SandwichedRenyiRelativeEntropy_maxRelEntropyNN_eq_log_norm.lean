-- Prove2me | Theorems.hex_b3.hex_ef.Thm_SandwichedRenyiRelativeEntropy_maxRelEntropyNN_eq_log_norm
-- name    : SandwichedRenyiRelativeEntropy.maxRelEntropyNN_eq_log_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:42:11.229873+00:00
-- url     : https://prove2.me/theorems/b3efde8d-1a68-5951-b844-da772c18ac59
-- title:
--   Sandwiched Renyi Relative Entropy: max Rel Entropy NN eq log norm
-- statement:
--   `maxRelEntropyNN` unfolds to the Frank–Lieb operator-norm form on the `SupportLE`
--       region (definitional).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/MaxRelativeEntropy/Monotonicity.lean#L366-L370
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/MaxRelativeEntropy/Monotonicity.lean#L366-L370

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

theorem SandwichedRenyiRelativeEntropy.maxRelEntropyNN_eq_log_norm {ρ σ : L ℋ}
    (hsupp : SupportLE ρ σ) :
    maxRelEntropyNN ρ σ =
      ((Real.log ‖CFC.rpow σ (-(1/2)) * ρ * CFC.rpow σ (-(1/2))‖ : ℝ) : EReal) := by sorry
