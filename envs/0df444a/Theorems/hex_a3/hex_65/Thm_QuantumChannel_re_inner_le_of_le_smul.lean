-- Prove2me | Theorems.hex_a3.hex_65.Thm_QuantumChannel_re_inner_le_of_le_smul
-- name    : QuantumChannel.re_inner_le_of_le_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:45:14.296798+00:00
-- url     : https://prove2.me/theorems/a365e6a8-b633-59d9-9a50-6a75be642e3d
-- title:
--   Quantum Channel: re inner le of le smul
-- statement:
--   From `ρ ≤ (lam:ℂ) • σ` we get `re ⟨ρ x, x⟩ ≤ lam * re ⟨σ x, x⟩`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/OperatorBridge.lean#L190-L205
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/OperatorBridge.lean#L190-L205

import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
set_option autoImplicit true
open QuantumChannel
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ]

theorem QuantumChannel.re_inner_le_of_le_smul {ρ σ : L ℋ} {lam : ℝ}
    (h : ρ ≤ (lam : ℂ) • σ) (x : ℋ) :
    RCLike.re (inner ℂ (ρ x) x) ≤ lam * RCLike.re (inner ℂ (σ x) x) := by sorry
