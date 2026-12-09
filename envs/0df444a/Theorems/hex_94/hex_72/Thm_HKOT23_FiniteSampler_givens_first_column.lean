-- Prove2me | Theorems.hex_94.hex_72.Thm_HKOT23_FiniteSampler_givens_first_column
-- name    : HKOT23.FiniteSampler.givens_first_column
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T10:50:14.496972+00:00
-- url     : https://prove2.me/theorems/94728626-7c92-53d3-a82b-a09e99c9c157
-- title:
--   Fix the first column by rotations in a special unitary subgroup
-- statement:
--   A subgroup containing every two-coordinate special unitary rotation can left-multiply any special unitary to make its first column the first basis vector.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Theorems.hex_98.hex_8a.Thm_HKOT23_FiniteSampler_two_level_givens_action
import Theorems.hex_03.hex_f1.Thm_HKOT23_FiniteSampler_givens_sweep_in_subgroup
open Matrix HKOT23.FiniteSampler

open Classical in
theorem HKOT23.FiniteSampler.givens_first_column (n : ℕ) (H : Subgroup (Matrix.specialUnitaryGroup (Fin (2+n)) ℂ))
    (hH : ∀ (e : Fin 2 ⊕ Fin n ≃ Fin (2+n))
      (D : Matrix.specialUnitaryGroup (Fin 2) ℂ),
      ∀ U : Matrix.specialUnitaryGroup (Fin (2+n)) ℂ,
        U.val = Matrix.reindex e e (Matrix.fromBlocks D.val 0 0 1) → U ∈ H)
    (U : Matrix.specialUnitaryGroup (Fin (2+n)) ℂ) :
    ∃ V ∈ H, ∀ i, (V*U).val i 0 = if i=0 then 1 else 0 := by sorry
