-- Prove2me | Theorems.hex_53.hex_17.Thm_QuantumLTF_Membership_Supplement_reversible_amplitude_pullback
-- name    : QuantumLTF.Membership.Supplement.reversible_amplitude_pullback
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T10:50:06.349637+00:00
-- url     : https://prove2.me/theorems/53171b02-dbc8-5762-a3bf-1ca82e107a1f
-- title:
--   Exact amplitude pullback for a reversible circuit
-- statement:
--   When a circuit permutes computational basis states, its output amplitude at each basis index is the input amplitude at the inverse permutation index.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks
open QAlgorithms QuantumLTF.Membership Matrix

open Classical in
theorem QuantumLTF.Membership.Supplement.reversible_amplitude_pullback {m : ℕ} (U : Matrix (Qubits m) (Qubits m) ℂ) (perm : Equiv.Perm (Qubits m))
    (hperm : ∀ z, act U (ket z) = ket (perm z))
    (ψ : EuclideanSpace ℂ (Qubits m)) (y : Qubits m) :
    act U ψ y = ψ (perm.symm y) := by sorry
