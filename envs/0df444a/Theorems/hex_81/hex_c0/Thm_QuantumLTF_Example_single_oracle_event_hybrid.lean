-- Prove2me | Theorems.hex_81.hex_c0.Thm_QuantumLTF_Example_single_oracle_event_hybrid
-- name    : QuantumLTF.Example.single_oracle_event_hybrid
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-03T10:13:31.635675+00:00
-- url     : https://prove2.me/theorems/81c06836-71fd-5ae3-a7bc-e2701434adef
-- title:
--   Single-oracle hybrid bound for computational-basis events
-- statement:
--   Run a fixed oracle circuit on the all-zero input with either of two unitary oracles. The computational-basis outcome probabilities have total mass one. For every set of outcomes, the absolute change in its probability is at most the query count times the operator norm of the difference of the two supplied unitaries. The query count includes forward, inverse, and controlled calls.
-- source:
--   Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3, proof of Theorem 5.12, PDF p. 80. The bound is the finite circuit and computational-basis specialization of the hybrid step used before equation (206) and in the output total-variation bound.

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_2a.hex_83.Def_QuantumLTF_Example_LowerModel

open QAlgorithms QuantumLTF.Membership QuantumLTF.Example Classical

theorem QuantumLTF.Example.single_oracle_event_hybrid {a m : ℕ}
    (c : OracleCircuit gates12 (fun _ : Fin 1 => a) m)
    (U V : Matrix (Qubits a) (Qubits a) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Qubits a) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Qubits a) ℂ) :
    (∑ x : Qubits m, prob (act (c.unitary fun _ => U) (zeroKet m)) x) = 1 ∧
    ∀ A : Qubits m → Prop,
      |probEvent (act (c.unitary fun _ => U) (zeroKet m)) A -
        probEvent (act (c.unitary fun _ => V) (zeroKet m)) A| ≤
          (c.queryCount 0 : ℝ) * specNorm (U - V) := by sorry
