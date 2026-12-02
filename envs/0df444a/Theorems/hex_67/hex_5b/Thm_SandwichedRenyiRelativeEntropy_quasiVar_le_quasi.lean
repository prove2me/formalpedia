-- Prove2me | Theorems.hex_67.hex_5b.Thm_SandwichedRenyiRelativeEntropy_quasiVar_le_quasi
-- name    : SandwichedRenyiRelativeEntropy.quasiVar_le_quasi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:26:51.53496+00:00
-- url     : https://prove2.me/theorems/675b071d-53e3-5718-9fc7-14cc68d52bab
-- title:
--   Sandwiched Renyi Relative Entropy: quasi Var le quasi
-- statement:
--   Upper bound on the variational functional for `α > 1`:
--       for all positive `H`, `quasiVar α ρ σ H ≤ sandwichedQuasi α ρ σ`.
--       Proof by the Young-inequality argument.
--
--   Source: arXiv:1306.5358v3, Lemma 4, variational upper bound, p.4 (proof).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/DefinitionCore.lean#L156-L194
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/DefinitionCore.lean#L156-L194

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

theorem SandwichedRenyiRelativeEntropy.quasiVar_le_quasi {α : ℝ} (hα : 1 < α) {ρ σ H : L ℋ}
    (hρ : ρ.IsPositive) (hσ : σ.IsPositive) (hH : H.IsPositive)
    (hσ_unit : IsUnit σ) :
    quasiVar α ρ σ H ≤ sandwichedQuasi α ρ σ := by sorry
