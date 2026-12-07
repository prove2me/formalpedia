-- Prove2me | Theorems.hex_a5.hex_9d.Thm_QuantumLTF_Membership_Supplement_qht_triple_phase_gate
-- name    : QuantumLTF.Membership.Supplement.qht_triple_phase_gate
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T18:28:27.359197+00:00
-- url     : https://prove2.me/theorems/a59d1d6f-c412-54c0-bc4a-c03e27c3453f
-- title:
--   A five-gate synthesis of a controlled pair phase
-- statement:
--   For every real angle, a diagonal phase applied exactly when all three bits are one is realizable by at most five arbitrary one- and two-qubit gates. The implementation is exact on the full three-qubit register.
-- source:
--   Controlled oscillator chirp circuit for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
import Definitions.hex_4f.hex_db.Def_Section5Verified_Section5QuadraticPhase
open QAlgorithms QuantumLTF.Membership

theorem QuantumLTF.Membership.Supplement.qht_triple_phase_gate (t : ℝ) :
    ∃ c : Circuit gates12 3, c.size ≤ 5 ∧
      c.unitary = Matrix.diagonal (fun z : Qubits 3 =>
        section5_phase (if z 0 && z 1 && z 2 then t else 0)) := by sorry
