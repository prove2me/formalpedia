-- Prove2me | Theorems.hex_87.hex_93.Thm_SandwichedRenyiRelativeEntropy_exists_quasiVar_eq_quasi_lt
-- name    : SandwichedRenyiRelativeEntropy.exists_quasiVar_eq_quasi_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:27:10.649291+00:00
-- url     : https://prove2.me/theorems/879338d0-13ca-5cd2-af3b-21454739b8f9
-- title:
--   Sandwiched Renyi Relative Entropy: exists quasi Var eq quasi lt
-- statement:
--   Attainment for `0 < α < 1`, as the direct corollary of the explicit optimizer.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/DefinitionCore.lean#L471-L476
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/DefinitionCore.lean#L471-L476

import Definitions.hex_d8.hex_cc.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteSet
import Definitions.hex_5f.hex_b4.Def_Quantum_QuantumEntropy_YoungInequalityLinear
import Definitions.hex_23.hex_5d.Def_Quantum_TraceInequality_LiebAndo_PositiveDefiniteGeometry
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_bf.hex_e8.Def_Quantum_QuantumEntropy_SandwichedRenyi_DefinitionCore
set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
universe u
variable {ℋ : Type u} [Qudit ℋ]

theorem SandwichedRenyiRelativeEntropy.exists_quasiVar_eq_quasi_lt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ρ σ : L ℋ} (hρ : ρ.IsPositive) (hσ : σ.IsPositive)
    (hσ_unit : IsUnit σ) (hρ_unit : IsUnit ρ) :
    ∃ H : L ℋ, H.IsPositive ∧ quasiVar α ρ σ H = sandwichedQuasi α ρ σ := by sorry
