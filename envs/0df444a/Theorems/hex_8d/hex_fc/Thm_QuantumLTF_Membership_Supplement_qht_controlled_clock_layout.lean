-- Prove2me | Theorems.hex_8d.hex_fc.Thm_QuantumLTF_Membership_Supplement_qht_controlled_clock_layout
-- name    : QuantumLTF.Membership.Supplement.qht_controlled_clock_layout
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T21:18:21.348387+00:00
-- url     : https://prove2.me/theorems/8dfc144e-9d75-5fbc-bd69-462f1eacf6b1
-- title:
--   Exact placement of a controlled operation on one clock wire
-- statement:
--   A unitary acting on a sample register and one control bit can be embedded on the sample register and any selected clock wire. The resulting circuit has the same size, preserves all clock bits, and acts on the sample register according to the selected bit. This supplies the physical wire placement in Hermite degree estimation.
-- source:
--   Hermite circuit formalization for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
open QAlgorithms QuantumLTF.Membership Thm49Primitives
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem QuantumLTF.Membership.Supplement.qht_controlled_clock_layout (q n : ℕ) (j : Fin n)
    (C : Circuit gates12 (q+1)) (A : Matrix (Qubits q) (Qubits q) ℂ)
    (hC : ∀ x y : Qubits q, ∀ b b' : Bool,
      C.unitary (Fin.snoc (α := fun _ => Bool) x b) (Fin.snoc (α := fun _ => Bool) y b') =
        if b = b' then if b then A x y else (1 : Matrix (Qubits q) (Qubits q) ℂ) x y else 0) :
    ∃ B : Circuit gates12 (q+n), B.size = C.size ∧
      ∀ x y : Qubits q, ∀ u v : Qubits n,
        B.unitary (Fin.append x u) (Fin.append y v) =
          if u = v then if u j then A x y else (1 : Matrix (Qubits q) (Qubits q) ℂ) x y else 0 := by sorry
