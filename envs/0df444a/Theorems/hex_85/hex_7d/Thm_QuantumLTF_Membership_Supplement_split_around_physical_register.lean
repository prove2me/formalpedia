-- Prove2me | Theorems.hex_85.hex_7d.Thm_QuantumLTF_Membership_Supplement_split_around_physical_register
-- name    : QuantumLTF.Membership.Supplement.split_around_physical_register
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T11:31:03.524538+00:00
-- url     : https://prove2.me/theorems/857da784-d917-50dc-8a0b-6c2d28548783
-- title:
--   Unique physical bitstring split into a register and its complement
-- statement:
--   Restriction to the embedded register and to the remaining wires gives a unique equivalence.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
open QAlgorithms

open Classical in
theorem QuantumLTF.Membership.Supplement.split_around_physical_register {a b : ℕ} (e : Fin a ↪ Fin b) :
    ∃ R : Qubits b ≃ (({i : Fin b // i ∉ Set.range e} → Bool) × Qubits a),
      (∀ y i, (R y).1 i = y i.1) ∧ (∀ y, (R y).2 = y ∘ e) ∧
      ∀ R' : Qubits b ≃ (({i : Fin b // i ∉ Set.range e} → Bool) × Qubits a),
        (∀ y i, (R' y).1 i = y i.1) → (∀ y, (R' y).2 = y ∘ e) → R' = R := by sorry
