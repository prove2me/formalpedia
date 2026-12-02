-- Prove2me | Theorems.hex_6b.hex_19.Thm_SandwichedRenyiRelativeEntropy_trace_mul_comm
-- name    : SandwichedRenyiRelativeEntropy.trace_mul_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:26:47.683936+00:00
-- url     : https://prove2.me/theorems/6b194cb1-c300-529d-ab82-c64a4a27f50c
-- title:
--   Sandwiched Renyi Relative Entropy: trace mul comm
-- statement:
--   Cyclic trace with unit cancellation:
--       Tr((P ρ P)(Q H Q)) = Tr(H ρ) when P Q = 1 and Q P = 1.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/DefinitionCore.lean#L111-L112
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/DefinitionCore.lean#L111-L112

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

theorem SandwichedRenyiRelativeEntropy.trace_mul_comm (f g : L ℋ) : Tr (f * g) = Tr (g * f) := by sorry
