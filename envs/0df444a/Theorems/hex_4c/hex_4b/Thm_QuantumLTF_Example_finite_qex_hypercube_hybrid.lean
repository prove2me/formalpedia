-- Prove2me | Theorems.hex_4c.hex_4b.Thm_QuantumLTF_Example_finite_qex_hypercube_hybrid
-- name    : QuantumLTF.Example.finite_qex_hypercube_hybrid
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-03T09:52:20.374955+00:00
-- url     : https://prove2.me/theorems/4c4b2465-05a0-51d3-aa96-5275c74cb84c
-- title:
--   Average-edge hybrid bound for finite quantum-example learning
-- statement:
--   Suppose a finite oracle circuit learns each member of a hypercube of homogeneous halfspaces with probability at least two thirds. Suppose disagreement at most twice the learning tolerance implies a Hamming distance of at most one sixteenth of the cube dimension. Then the query count multiplied by the mean operator-norm distance between the unitary oracles along directed cube edges is at least one quarter. Decode to a nearest member of the family in Gaussian disagreement and apply the averaged Assouad inequality and the quantum hybrid bound.
-- source:
--   Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3, Section 5.6, Lemmas 5.3–5.4 and proof of Theorem 5.12, PDF pp. 75–80. This version averages over edges.

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_2a.hex_83.Def_QuantumLTF_Example_LowerModel

open QAlgorithms QuantumLTF.Membership QuantumLTF.Example Classical

theorem QuantumLTF.Example.finite_qex_hypercube_hybrid (n : ℕ) (hn : 2 ≤ n)
    (ε : ℝ) (q m : ℕ)
    (w : SignString (n-1) → EuclideanSpace ℝ (Fin n))
    (U : SignString (n-1) → Matrix (Qubits (n*q+1)) (Qubits (n*q+1)) ℂ)
    (hU : ∀ z, U z ∈ Matrix.unitaryGroup (Qubits (n*q+1)) ℂ)
    (c : OracleCircuit gates12 (fun _ : Fin 1 => n*q+1) m)
    (decode : Qubits m → (EuclideanSpace ℝ (Fin n) → ℤ))
    (hsep : ∀ z z', disagree (ltf (w z) 0) (ltf (w z') 0) ≤ 2*ε →
      (hamming z z' : ℝ) ≤ ((n-1 : ℕ) : ℝ)/16)
    (hsucc : ∀ z, probEvent (act (c.unitary fun _ => U z) (zeroKet m))
      (fun x => disagree (decode x) (ltf (w z) 0) ≤ ε) ≥ 2/3) :
    (1/4 : ℝ) ≤ (c.queryCount 0 : ℝ) *
      ((∑ z : SignString (n-1), ∑ i : Fin (n-1),
          specNorm (U z - U (Function.update z i (!(z i))))) /
        ((Fintype.card (SignString (n-1)) : ℝ) * ((n-1 : ℕ) : ℝ))) := by sorry
