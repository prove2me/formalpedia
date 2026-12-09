-- Prove2me | Theorems.hex_a1.hex_00.Thm_QuantumLTF_Membership_Supplement_embed_physical_circuit
-- name    : QuantumLTF.Membership.Supplement.embed_physical_circuit
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T10:17:25.863169+00:00
-- url     : https://prove2.me/theorems/a1007577-f61b-54ea-83cb-b23eaa913c70
-- title:
--   Circuit placement on an arbitrary injection of physical wires
-- statement:
--   Relabel a circuit onto the image of a wire injection without changing its size. Its unitary is the exact embedded local operator, and a classical permutation circuit updates precisely the designated wires.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks
open QAlgorithms QuantumLTF.Membership Thm49Primitives Thm410Router

open Classical in
theorem QuantumLTF.Membership.Supplement.embed_physical_circuit {S : Set Gate} {n m : ℕ} (c : Circuit S n) (e : Fin n ↪ Fin m) :
    ∃ C : Circuit S m, C.size = c.size ∧
      C.unitary = embedOp c.unitary e ∧
      ∀ (f : Qubits n → Qubits n),
        (∀ x y, c.unitary y x = if y = f x then 1 else 0) →
        ∀ x y, C.unitary y x = if y = updateOn e x (f (x ∘ e)) then 1 else 0 := by sorry
