-- Prove2me | Theorems.hex_a4.hex_26.Thm_SandwichedRenyiRelativeEntropy_traceConjPow_eq_direct
-- name    : SandwichedRenyiRelativeEntropy.traceConjPow_eq_direct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:26:51.826166+00:00
-- url     : https://prove2.me/theorems/a4262380-c822-5912-b245-c754c3cb12a1
-- title:
--   Sandwiched Renyi Relative Entropy: trace Conj Pow eq direct
-- statement:
--   The Sandwiched Renyi Relative Entropy construction uses the trace Conj Pow eq direct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/DefinitionCore.lean#L91-L94
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/DefinitionCore.lean#L91-L94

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
open LiebAndoTrace GeneralizedPerspectiveFunction
universe uDef
variable {ℋ : Type uDef} [Qudit ℋ]
variable [Nontrivial ℋ]
omit [Nontrivial ℋ]

theorem SandwichedRenyiRelativeEntropy.traceConjPow_eq_direct (p : ℝ) (B A : L ℋ) :
    traceConjPow (ℋ := ℋ) p B A =
      (Tr (CFC.rpow (star B * CFC.rpow A p * B) (1 / p))).re := by sorry
