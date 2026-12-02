-- Prove2me | Theorems.hex_92.hex_98.Thm_SandwichedRenyiRelativeEntropy_sInf_maxRelSet_eq_norm
-- name    : SandwichedRenyiRelativeEntropy.sInf_maxRelSet_eq_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:42:11.685699+00:00
-- url     : https://prove2.me/theorems/92989828-c68c-5cf9-b465-24f481897876
-- title:
--   Sandwiched Renyi Relative Entropy: s Inf max Rel Set eq norm
-- statement:
--   **Frank–Lieb operator-norm form.** For non-negative `ρ, σ` with `SupportLE ρ σ`,
--       `inf{λ ≥ 0 : ρ ≤ λ σ} = ‖σ^{-1/2} ρ σ^{-1/2}‖`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/MaxRelativeEntropy/Monotonicity.lean#L195-L233
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/MaxRelativeEntropy/Monotonicity.lean#L195-L233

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

theorem SandwichedRenyiRelativeEntropy.sInf_maxRelSet_eq_norm {ρ σ : L ℋ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hsupp : SupportLE ρ σ) :
    sInf (maxRelSet ρ σ) = ‖CFC.rpow σ (-(1/2)) * ρ * CFC.rpow σ (-(1/2))‖ := by sorry
