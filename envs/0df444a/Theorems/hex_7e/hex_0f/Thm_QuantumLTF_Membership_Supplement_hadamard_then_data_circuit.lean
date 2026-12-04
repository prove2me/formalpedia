-- Prove2me | Theorems.hex_7e.hex_0f.Thm_QuantumLTF_Membership_Supplement_hadamard_then_data_circuit
-- name    : QuantumLTF.Membership.Supplement.hadamard_then_data_circuit
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-03T17:15:30.72825+00:00
-- url     : https://prove2.me/theorems/7e0fc01a-c24f-5769-b935-9c2c817af328
-- title:
--   Hadamard on a label wire followed by a fixed data circuit
-- statement:
--   Insert one label wire between the data register and its workspace. Apply a Hadamard to the label wire and then apply the supplied data circuit on the other wires. The circuit uses one extra gate. Its output in each label branch is the supplied circuit applied to the corresponding linear combination of input branches.
-- source:
--   Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3, Theorem 5.2 proof, PDF pp. 62–63. General circuit semantics for its label and data operations.

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_97.hex_23.Def_QuantumLTF_Membership_Supplement_ForwardOnly
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist

import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates


open QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement Classical

theorem QuantumLTF.Membership.Supplement.hadamard_then_data_circuit (N a : ℕ)
    (V : Circuit gates12 (N+a)) :
    ∃ W : Circuit gates12 (N+1+a), W.size = V.size + 1 ∧
      ∀ (ψ : EuclideanSpace ℂ (Qubits (N+1+a))) (r : Qubits N) (b : Bool) (s : Qubits a),
        act W.unitary ψ (Fin.append (Fin.snoc (α := fun _ => Bool) r b) s) =
          act V.unitary (WithLp.toLp 2 fun x : Qubits (N+a) =>
            ∑ t : Bool, hadamard b t * ψ (Fin.append
              (Fin.snoc (α := fun _ => Bool) (x ∘ Fin.castAddEmb a) t)
              (fun j => x (Fin.natAdd N j)))) (Fin.append r s) := by sorry
