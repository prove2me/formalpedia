-- Prove2me | Theorems.hex_95.hex_b0.Thm_QuantumLTF_Membership_Supplement_hermite_phase_postprocessor
-- name    : QuantumLTF.Membership.Supplement.hermite_phase_postprocessor
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-03T17:06:41.478792+00:00
-- url     : https://prove2.me/theorems/95b09f78-0309-5a59-a6ca-2f9669557993
-- title:
--   Gate-efficient Hermite postprocessing of a supplied Gaussian example ket
-- statement:
--   The input is a supplied finite Gaussian example ket with zero ancillas. Construct an oracle-free circuit that applies a Hadamard to the label qubit and the inverse discrete Hermite transform to the coordinate registers. The label-one branch is normalized and its low-degree coefficients are within the stated tolerance of the continuous Hermite coefficients. The circuit has the gate bound of Theorem 5.2 and is uniform in the unknown direction.
-- source:
--   Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3, Theorem 5.2 proof, PDF pp. 62–63, equations (160)–(166).

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_97.hex_23.Def_QuantumLTF_Membership_Supplement_ForwardOnly
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist

open QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement Classical

theorem QuantumLTF.Membership.Supplement.hermite_phase_postprocessor :
    ∃ C : ℝ, 0 < C ∧ ∃ C' : ℝ, 0 < C' ∧
      ∀ (n D : ℕ) (η : ℝ), 2 ≤ D → 0 < η → η < 1 / 2 → Real.log (4 * n / η) < D →
      ∀ q : ℕ,
        64 * (n : ℝ) ^ 2 * (D + 1) ≤ 2 ^ q →
        20736 * (n : ℝ) ^ 2 * (D + 1) / η ^ 2 ≤ 2 ^ q →
        165888 * (n : ℝ) / η ^ 4 ≤ 2 ^ q →
        4 / Real.pi * Real.log (12 * Real.sqrt (2 * n) / η) ≤ 2 ^ q →
        C * (D : ℝ) ^ (9 / 4 : ℝ) * (4 * n / η) ^ (13 / 4 : ℝ) ≤ 2 ^ q →
        ∃ (a : ℕ) (V : Circuit gates12 (n*q+1+a)) (F0 : EuclideanSpace ℂ (Qubits (n*q+a))),
          (V.size : ℝ) ≤ C' * n * Real.log (2 ^ q) ^ 3 * Real.log (4 * n / η) ∧
          ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
            ∃ Fw : EuclideanSpace ℂ (Qubits (n*q+a)), ‖Fw‖ = 1 ∧
              (∀ (r : Qubits (n*q)) (y : Bool) (s : Qubits a),
                act V.unitary (WithLp.toLp 2 fun z : Qubits (n*q+1+a) =>
                  if ∀ i : Fin (n*q+1+a), i ∉ Set.range (Fin.castAddEmb a : Fin (n*q+1) ↪ Fin (n*q+1+a)) →
                      z i = false
                  then qexKet (q := q) w (z ∘ Fin.castAddEmb a) else 0)
                    (Fin.append (Fin.snoc (α := fun _ => Bool) r y) s) =
                    (1 / Real.sqrt 2 : ℂ) * (if y then Fw (Fin.append r s) else F0 (Fin.append r s))) ∧
              projDist n q a D w Fw ≤ η := by sorry
