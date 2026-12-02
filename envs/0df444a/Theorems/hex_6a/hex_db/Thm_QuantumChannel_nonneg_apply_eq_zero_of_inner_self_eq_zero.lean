-- Prove2me | Theorems.hex_6a.hex_db.Thm_QuantumChannel_nonneg_apply_eq_zero_of_inner_self_eq_zero
-- name    : QuantumChannel.nonneg_apply_eq_zero_of_inner_self_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:35:56.087961+00:00
-- url     : https://prove2.me/theorems/6adb8edd-5792-5347-ac86-0d62fba808f3
-- title:
--   Quantum Channel: nonneg apply eq zero of inner self eq zero
-- statement:
--   For a non-negative operator `A`, `re ⟨A x, x⟩ = 0` implies `A x = 0`.
--
--       **Proof**: For positive `A`, take `s := CFC.sqrt A`. Then `s` is symmetric,
--       `s * s = A`, and `re ⟨A x, x⟩ = re ⟨s (s x), x⟩ = re ⟨s x, s x⟩ = ‖s x‖² = 0`.
--       Hence `s x = 0` and `A x = s (s x) = 0`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/OperatorBridge.lean#L147-L152
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/OperatorBridge.lean#L147-L152

import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
set_option autoImplicit true
open QuantumChannel
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u

theorem QuantumChannel.nonneg_apply_eq_zero_of_inner_self_eq_zero
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {A : L ℋ} (hA : 0 ≤ A) {x : ℋ}
    (h_inner : RCLike.re (inner ℂ (A x) x) = 0) :
    A x = 0 := by sorry
