-- Prove2me | Theorems.hex_ab.hex_78.Thm_QuantumLTF_Membership_Supplement_finite_tomography_orientation_probability
-- name    : QuantumLTF.Membership.Supplement.finite_tomography_orientation_probability
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-03T17:40:05.161554+00:00
-- url     : https://prove2.me/theorems/ab78af27-6d41-52f1-b908-28137206c006
-- title:
--   Success of three-example orientation for the finite tomography output
-- statement:
--   Given a finite tomography circuit with fidelity success mass at least 11/12 at tolerance ε²/1152, restrict its dyadic real and imaginary output components to the coordinates of the real target and select the component with larger norm. Orient this raw dyadic direction using three independent Gaussian-grid examples. Under the uniform grid lower bound and for 0<ε<1, the joint probability of a nonzero output with normalized error at most ε is at least 73/96. The classical and quantum transcript weights are the Born probabilities of the supplied finite estimator.
-- source:
--   Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3, Theorem 5.6 proof, tomography phase recovery and orientation; finite-circuit probability component used again in Theorem 5.8.

import Mathlib
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_a0.hex_b3.Def_Section5Verified_Section5OrientationAmplification
import Definitions.hex_10.hex_19.Def_Section5Verified_Section5OrientationDecision

open QAlgorithms QuantumLTF.Example QuantumLTF.Membership Matrix
set_option autoImplicit false

open Classical in
theorem QuantumLTF.Membership.Supplement.finite_tomography_orientation_probability
    {b m n q : ℕ} (P : HKOT23.PureTomography b m) (e : Fin n ↪ Qubits b)
    (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ = 1) (u : EuclideanSpace ℂ (Qubits b))
    (hu : ‖u‖ = 1) (hreal : ∀ i, u (e i) = (w i : ℂ))
    (hn : 1 ≤ n) (hgrid : (2:ℝ)^40 * (n:ℝ)^2 ≤ (2:ℝ)^q)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1)
    (htomo : 11/12 ≤ P.success u (ε^2/1152)) :
    let T := Qubits P.seedBits × (Fin m → Qubits b) × Qubits (P.seedBits+m*b+P.workspace)
    let p : T → ℝ := fun ⟨r,x,z⟩ =>
      (Fintype.card (Qubits P.seedBits) : ℝ)⁻¹ *
        (∏ j, Complex.normSq (((P.basisCircuit r j).unitary *ᵥ u.ofLp) (x j))) *
        Complex.normSq (P.post.unitary z (P.input r x))
    let est : T → EuclideanSpace ℝ (Fin n) := fun t =>
      let a := (WithLp.toLp 2 fun i : Fin n => readFp (P.realWires (e i)) P.fractionalBits t.2.2 :
        EuclideanSpace ℝ (Fin n))
      let b' := (WithLp.toLp 2 fun i : Fin n => readFp (P.imagWires (e i)) P.fractionalBits t.2.2 :
        EuclideanSpace ℝ (Fin n))
      if ‖b'‖ ≤ ‖a‖ then a else b'
    (∑ t : T, ∑ z : Qubits (n*q) × Qubits (n*q) × Qubits (n*q),
      if section5_oriented_direction w (est t) z ≠ 0 ∧
          ‖NormedSpace.normalize (section5_oriented_direction w (est t) z) - w‖ ≤ ε
      then p t * section5_three_qex_weight n q z else 0) ≥ 73/96 := by sorry
