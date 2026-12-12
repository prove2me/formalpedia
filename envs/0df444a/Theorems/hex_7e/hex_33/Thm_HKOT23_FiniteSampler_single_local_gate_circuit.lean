-- Prove2me | Theorems.hex_7e.hex_33.Thm_HKOT23_FiniteSampler_single_local_gate_circuit
-- name    : HKOT23.FiniteSampler.single_local_gate_circuit
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-12T17:25:08.002361+00:00
-- url     : https://prove2.me/theorems/7e33962b-a9d0-5693-8f0f-6e63656b23cb
-- title:
--   One gate for a local unitary on a nonempty register
-- statement:
--   Implement an embedded unitary on at most two qubits. A scalar phase uses a spare physical wire when its formal arity is zero.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Membership Matrix Thm49Primitives

theorem HKOT23.FiniteSampler.single_local_gate_circuit {b q : ℕ} (hb : 1 ≤ b) (hq : q ≤ 2)
    (e : Fin q ↪ Fin b) (A : Matrix.unitaryGroup (Qubits q) ℂ) :
    ∃ C : Circuit gates12 b, C.size ≤ 1 ∧ C.unitary = embedOp A.val e := by sorry
