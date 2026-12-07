-- Prove2me | Theorems.hex_4d.hex_45.Thm_QuantumLTF_Membership_Supplement_qht_controlled_oscillator_chirp
-- name    : QuantumLTF.Membership.Supplement.qht_controlled_oscillator_chirp
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T19:00:46.887091+00:00
-- url     : https://prove2.me/theorems/4d4509a3-396f-5010-bda9-8e31db4f1e42
-- title:
--   Controlled discrete oscillator factorization
-- statement:
--   On $q$ sample qubits and one final control qubit, exactly implement the discrete momentum–position–momentum chirp product on control one and the identity on control zero. The circuit uses at most $19q^2+11q+7$ arbitrary one- and two-qubit gates.
-- source:
--   Controlled oscillator simulation for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
import Definitions.hex_f4.hex_89.Def_Section5Verified_Section5OscillatorFactors
open QAlgorithms QuantumLTF.Membership QuantumLTF.Example

theorem QuantumLTF.Membership.Supplement.qht_controlled_oscillator_chirp
    (q : ℕ) (hq : 0 < q) (a b : ℝ) :
    ∃ c : Circuit gates12 (q+1), c.size ≤ 19*q^2+11*q+7 ∧
      ∀ y z : Qubits (q+1),
        c.unitary y z = if y (Fin.last q) = z (Fin.last q) then
          if y (Fin.last q) then
            section5_oscillator_chirps q a b (Fin.init y) (Fin.init z)
          else (1 : Matrix (Qubits q) (Qubits q) ℂ) (Fin.init y) (Fin.init z)
        else 0 := by sorry
