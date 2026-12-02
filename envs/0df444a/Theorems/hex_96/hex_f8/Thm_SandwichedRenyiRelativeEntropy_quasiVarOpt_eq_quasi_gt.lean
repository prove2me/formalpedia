-- Prove2me | Theorems.hex_96.hex_f8.Thm_SandwichedRenyiRelativeEntropy_quasiVarOpt_eq_quasi_gt
-- name    : SandwichedRenyiRelativeEntropy.quasiVarOpt_eq_quasi_gt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:26:49.847021+00:00
-- url     : https://prove2.me/theorems/96f86fb7-b42a-58a8-b3c1-6da50992e8e6
-- title:
--   Sandwiched Renyi Relative Entropy: quasi Var Opt eq quasi gt
-- statement:
--   The explicit optimizer realizes the variational supremum for `α > 1`.
--
--   Source: arXiv:1306.5358v3, chapter-level reference (no numbered correspondence).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/DefinitionCore.lean#L210-L292
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/DefinitionCore.lean#L210-L292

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

theorem SandwichedRenyiRelativeEntropy.quasiVarOpt_eq_quasi_gt {α : ℝ} (hα : 1 < α) {ρ σ : L ℋ}
    (hρ : ρ.IsPositive) (hσ : σ.IsPositive)
    (hσ_unit : IsUnit σ) :
    quasiVar α ρ σ (quasiVarOpt α ρ σ) = sandwichedQuasi α ρ σ := by sorry
