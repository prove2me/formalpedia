-- Prove2me | Theorems.hex_80.hex_54.Thm_QuantumChannel_isPositive_conj
-- name    : QuantumChannel.isPositive_conj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:45:05.784141+00:00
-- url     : https://prove2.me/theorems/80549e22-4094-5b04-b3e1-a8c18a1ad5de
-- title:
--   Quantum Channel: is Positive conj
-- statement:
--   Conjugation by a self-adjoint operator preserves positivity: A * B * A ≥ 0 when A† = A,
--     B ≥
--     0.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/OperatorBridge.lean#L52-L58
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/OperatorBridge.lean#L52-L58

import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
set_option autoImplicit true
open QuantumChannel
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ]

theorem QuantumChannel.isPositive_conj {A : L ℋ} (hA : IsSelfAdjoint A) {B : L ℋ} (hB : B.IsPositive) :
    (A * B * A).IsPositive := by sorry
