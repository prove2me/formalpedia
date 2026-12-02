-- Prove2me | Theorems.hex_cc.hex_7c.Thm_SandwichedRenyiRelativeEntropy_maxRelSet_pos_lowerBound
-- name    : SandwichedRenyiRelativeEntropy.maxRelSet_pos_lowerBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:37:15.869503+00:00
-- url     : https://prove2.me/theorems/cc7c017c-4f87-512b-9939-30f37c53cac7
-- title:
--   Sandwiched Renyi Relative Entropy: max Rel Set pos lower Bound
-- statement:
--   For nonneg `ρ ≠ 0` with `SupportLE ρ σ`, `maxRelSet ρ σ` has a strictly positive
--     lower bound.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/MaxRelativeEntropy/Defs.lean#L46-L67
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/MaxRelativeEntropy/Defs.lean#L46-L67

import Definitions.hex_ed.hex_b0.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Defs
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_c8.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Defs
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]

theorem SandwichedRenyiRelativeEntropy.maxRelSet_pos_lowerBound {ρ σ : L ℋ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hρ0 : ρ ≠ 0)
    (hsupp : SupportLE ρ σ) :
    ∃ c > (0 : ℝ), ∀ lam ∈ maxRelSet ρ σ, c ≤ lam := by sorry
