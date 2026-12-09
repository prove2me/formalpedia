-- Prove2me | Theorems.hex_d0.hex_4b.Thm_QuantumLTF_Membership_Supplement_compile_tomography_orientation_output_law
-- name    : QuantumLTF.Membership.Supplement.compile_tomography_orientation_output_law
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-03T17:54:13.790322+00:00
-- url     : https://prove2.me/theorems/d04bf091-32ce-5dc9-b4fa-688d0153dd18
-- title:
--   Circuit assembly for the exact output law of finite tomography and orientation
-- statement:
--   Given the finite pure-state tomography interface, lay out the coherent basis-selection circuit, its classical postprocessor, and three quantum-example registers with the prescribed resource bounds. The measured fixed-point vector must have exactly the finite law obtained by first sampling the tomography transcript, then independently sampling three Gaussian-grid examples and orienting the larger dyadic real or imaginary component by majority. The equality is required for every predicate on the raw output, so circuit assembly is independent of the statistical error analysis.
-- source:
--   Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3, Theorem 5.6 proof, the coherent tomography measurements and classical orientation stages.

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_6f.hex_de.Def_QuantumLTF_Membership_readFp
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_97.hex_23.Def_QuantumLTF_Membership_Supplement_ForwardOnly
import Definitions.hex_b2.hex_b3.Def_QuantumLTF_Membership_Supplement_IsStateOnSpan
import Definitions.hex_83.hex_19.Def_QuantumLTF_Membership_Supplement_dirTensorPow
import Definitions.hex_e2.hex_b0.Def_QuantumLTF_Membership_Supplement_padDensity
import Definitions.hex_2a.hex_4c.Def_QuantumLTF_Membership_Supplement_probMixed

import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography

import Definitions.hex_a0.hex_b3.Def_Section5Verified_Section5OrientationAmplification
import Definitions.hex_10.hex_19.Def_Section5Verified_Section5OrientationDecision
open Matrix QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement

open Classical in
theorem QuantumLTF.Membership.Supplement.compile_tomography_orientation_output_law
    (engine : ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ,
      ∀ b : ℕ, 1 ≤ b → ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
      ∃ m : ℕ, ∃ P : HKOT23.PureTomography b m,
        P.HasSelectionSemantics ∧
        (m : ℝ) ≤ C*(2:ℝ)^b/τ ∧
        (P.seedBits : ℝ) ≤ C*(2:ℝ)^b/τ*(b+1)^k*(1+Real.log (1/τ)) ∧
        (∀ r j, ((P.basisCircuit r j).size : ℝ) ≤ C*(b+1)^k*(1+Real.log (1/τ))) ∧
        (P.selection.size : ℝ)+(P.seedBits : ℝ) ≤ C*(m:ℝ)*(b+1)^k*(1+Real.log (1/τ)) ∧
        (P.post.size : ℝ) ≤ C*((2:ℝ)^b/τ)^k ∧
        (P.width : ℝ)+(P.fractionalBits : ℝ) ≤ C*(1+Real.log ((2:ℝ)^b/τ))^k ∧
        ∀ u : EuclideanSpace ℂ (Qubits b), ‖u‖=1 →
          1-((2:ℝ)^b)⁻¹^100 ≤ P.success u τ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ C' : ℝ, 0 < C' ∧ ∃ K' : ℕ,
      ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ K : ℕ, C * n / ε ^ 2 ≤ K → ∀ q : ℕ, c * (n : ℝ) ^ 2 / ε ^ 2 ≤ 2 ^ q →
      ∀ s : ℕ, n ≤ 2 ^ s →
        ∃ (e : ℕ) (cq : OracleCircuit gates12 (fun _ : Fin 1 => n * q + 1) (K * s + e))
          (pp : Circuit gatesRev (K * s + e)) (ℓo fo : ℕ) (ov : Fin n → (Fin ℓo ↪ Fin (K * s + e))),
          Uncontrolled cq ∧ ForwardOnly cq ∧ cq.queryCount 0 ≤ 3 ∧
          (cq.gateCount : ℝ) ≤ C' * (n / ε ^ 2) * (1 + Real.log (1 / ε)) * Real.log n ^ K' ∧
          (pp.size : ℝ) ≤ C' * (n / ε) ^ K' ∧
          ∃ (b m : ℕ) (P : HKOT23.PureTomography b m) (ι : Fin n ↪ Qubits b)
            (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Qubits b)),
          (2:ℝ)^40 * (n:ℝ)^2 ≤ (2:ℝ)^q ∧
          ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
          ∀ U : Matrix (Qubits (n * q + 1)) (Qubits (n * q + 1)) ℂ, IsQEX (q := q) w U →
            ‖u w‖ = 1 ∧ (∀ i, u w (ι i) = (w i : ℂ)) ∧ 11/12 ≤ P.success (u w) (ε^2/1152) ∧
            (pp.unitary * cq.unitary (fun _ => U)) ∈ Matrix.unitaryGroup (Qubits (K*s+e)) ℂ ∧
            ∀ E : EuclideanSpace ℝ (Fin n) → Prop,
              probMixed (pp.unitary * cq.unitary (fun _ => U)) (padDensity e (dirTensorPow s K w))
                (fun z => E (WithLp.toLp 2 fun i => readFp (ov i) fo z)) =
              ∑ t : Qubits P.seedBits × (Fin m → Qubits b) × Qubits (P.seedBits+m*b+P.workspace),
                ∑ z : Qubits (n*q) × Qubits (n*q) × Qubits (n*q),
                let a := (WithLp.toLp 2 fun i : Fin n => readFp (P.realWires (ι i)) P.fractionalBits t.2.2 :
                  EuclideanSpace ℝ (Fin n))
                let b' := (WithLp.toLp 2 fun i : Fin n => readFp (P.imagWires (ι i)) P.fractionalBits t.2.2 :
                  EuclideanSpace ℝ (Fin n))
                let r := if ‖b'‖ ≤ ‖a‖ then a else b'
                if E (section5_oriented_direction w r z) then
                  ((Fintype.card (Qubits P.seedBits) : ℝ)⁻¹ *
                    (∏ j, Complex.normSq (((P.basisCircuit t.1 j).unitary *ᵥ (u w).ofLp) (t.2.1 j))) *
                    Complex.normSq (P.post.unitary t.2.2 (P.input t.1 t.2.1))) *
                    section5_three_qex_weight n q z
                else 0 := by sorry
