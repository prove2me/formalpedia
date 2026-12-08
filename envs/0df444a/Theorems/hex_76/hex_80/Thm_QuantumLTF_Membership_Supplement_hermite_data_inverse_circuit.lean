-- Prove2me | Theorems.hex_76.hex_80.Thm_QuantumLTF_Membership_Supplement_hermite_data_inverse_circuit
-- name    : QuantumLTF.Membership.Supplement.hermite_data_inverse_circuit
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-03T17:15:31.833299+00:00
-- url     : https://prove2.me/theorems/76806216-3db6-576b-a48c-a1b5f264f739
-- title:
--   Parallel inverse Hermite transform on the clean data registers
-- statement:
--   On the normalized discretized phase state with zero workspace, an oracle-free data circuit applies the inverse Hermite transform and achieves the low-degree coefficient error and gate bound of Theorem 5.2. The label qubit and the unsigned branch are absent from this data-only statement.
-- source:
--   Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3, Theorem 5.2, equations (160)–(166), PDF pp. 62–63. Uses the finite quantum Hermite transform of Jain et al., Theorem 19.

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_97.hex_23.Def_QuantumLTF_Membership_Supplement_ForwardOnly
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist

import Definitions.hex_b9.hex_72.Def_Section5Verified_Section5DiscretizationLemma


open QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement Classical

theorem QuantumLTF.Membership.Supplement.hermite_data_inverse_circuit :
    ∃ C : ℝ, 0 < C ∧ ∃ C' : ℝ, 0 < C' ∧
      ∀ (n D : ℕ) (η : ℝ), 1 ≤ n → 2 ≤ D → 0 < η → η < 1 / 2 → Real.log (4 * n / η) < D →
      ∀ q : ℕ,
        64 * (n : ℝ) ^ 2 * (D + 1) ≤ 2 ^ q →
        20736 * (n : ℝ) ^ 2 * (D + 1) / η ^ 2 ≤ 2 ^ q →
        165888 * (n : ℝ) / η ^ 4 ≤ 2 ^ q →
        4 / Real.pi * Real.log (12 * Real.sqrt (2 * n) / η) ≤ 2 ^ q →
        C * (D : ℝ) ^ (9 / 4 : ℝ) * (4 * n / η) ^ (13 / 4 : ℝ) ≤ 2 ^ q →
        ∃ (a : ℕ) (V : Circuit gates12 (n*q+a)),
          (V.size : ℝ) ≤ C' * n * Real.log (2 ^ q) ^ 3 * Real.log (4 * n / η) ∧
          ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
            projDist n q a D w (act V.unitary (WithLp.toLp 2 fun z : Qubits (n*q+a) =>
              if ∀ j : Fin a, z (Fin.natAdd (n*q) j) = false
              then section5_qex_phase_input w q (z ∘ Fin.castAddEmb a) else 0)) ≤ η := by sorry
