-- Prove2me | Theorems.hex_c5.hex_ae.Thm_HKOT23_FiniteSampler_uniform_controlled_synthesis_for_finite_entries
-- name    : HKOT23.FiniteSampler.uniform_controlled_synthesis_for_finite_entries
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T16:50:35.841098+00:00
-- url     : https://prove2.me/theorems/c5aebca1-be83-5991-85e6-17bc3d92d191
-- title:
--   Uniform exact synthesis of a controlled finite-entry gate
-- statement:
--   Compile exact controlled versions of a finite-entry unitary family with a common gate-count bound. The flag is the last wire.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Theorems.hex_e3.hex_ee.Thm_HKOT23_FiniteSampler_uniform_synthesis_for_finite_entries

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Membership Matrix Thm49Primitives

open Classical in
theorem HKOT23.FiniteSampler.uniform_controlled_synthesis_for_finite_entries (q : ℕ) (F : Finset ℂ) :
    ∃ K : ℕ, ∀ U : Matrix.unitaryGroup (Qubits q) ℂ, (∀ i j, U.val i j ∈ F) →
      ∃ C : Circuit gates12 (q+1), C.size ≤ K ∧
        ∀ x y, C.unitary x y =
          if x (Fin.last q) = y (Fin.last q) then
            if x (Fin.last q) then U.val (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)
            else (1 : Matrix (Qubits q) (Qubits q) ℂ) (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)
          else 0 := by sorry
