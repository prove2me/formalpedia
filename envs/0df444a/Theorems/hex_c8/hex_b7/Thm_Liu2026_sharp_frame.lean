-- Prove2me | Theorems.hex_c8.hex_b7.Thm_Liu2026_sharp_frame
-- name    : Liu2026.sharp_frame
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T20:53:03.610798+00:00
-- url     : https://prove2.me/theorems/c8b7717e-3e23-5684-9dc1-50bac72104a5
-- title:
--   Theorem 1, sharpness: the conclusion fails at n = m+1 (frame form)
-- statement:
--   For every m there are m Hermitian matrices of size m + 1 with no two-frame Q making every Q^H A_j Q a real scalar.
-- source:
--   B. Liu, Rank-two scalar compressions and the dimension threshold for a correctable qubit, arXiv:2612.14414 (2026), Theorem 1 (last sentence) and Proposition 3

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib

namespace Liu2026

open Matrix

theorem sharp_frame (m : ℕ) :
    ∃ A : Fin m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ, (∀ j, (A j).IsHermitian) ∧
      ¬ ∃ Q : Matrix (Fin (m + 1)) (Fin 2) ℂ, IsFrame Q ∧ ∀ j, ScalarOn Q (A j) := by
  sorry

end Liu2026
