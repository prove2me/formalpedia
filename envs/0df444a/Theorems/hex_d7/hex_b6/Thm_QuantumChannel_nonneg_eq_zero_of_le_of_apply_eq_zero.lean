-- Prove2me | Theorems.hex_d7.hex_b6.Thm_QuantumChannel_nonneg_eq_zero_of_le_of_apply_eq_zero
-- name    : QuantumChannel.nonneg_eq_zero_of_le_of_apply_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:35:57.016378+00:00
-- url     : https://prove2.me/theorems/d7b6312d-3f81-5ee0-b342-0393074122a1
-- title:
--   Quantum Channel: nonneg eq zero of le of apply eq zero
-- statement:
--   For non-negative `A ≤ B`, `B x = 0 ⇒ A x = 0`.
--
--       **Proof**: From `A ≤ B`, `0 ≤ A`, and `B x = 0`, derive `re ⟨A x, x⟩ = 0`, then
--       apply `nonneg_apply_eq_zero_of_inner_self_eq_zero`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/OperatorBridge.lean#L170-L174
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/OperatorBridge.lean#L170-L174

import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
set_option autoImplicit true
open QuantumChannel
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u

theorem QuantumChannel.nonneg_eq_zero_of_le_of_apply_eq_zero
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {A B : L ℋ} (hA : 0 ≤ A) (hAB : A ≤ B) {x : ℋ} (hx : B x = 0) :
    A x = 0 := by sorry
