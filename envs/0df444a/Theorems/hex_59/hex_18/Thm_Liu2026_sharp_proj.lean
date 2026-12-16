-- Prove2me | Theorems.hex_59.hex_18.Thm_Liu2026_sharp_proj
-- name    : Liu2026.sharp_proj
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T20:40:33.104771+00:00
-- url     : https://prove2.me/theorems/5918b601-4019-500d-b3d4-95482b79072b
-- title:
--   Theorem 1, sharpness: the conclusion fails at n = m+1 (projection form)
-- statement:
--   For every m there are m Hermitian matrices of size m + 1 with no rank-two projection P making every P A_j P a real multiple of P.
-- source:
--   B. Liu, Rank-two scalar compressions and the dimension threshold for a correctable qubit, arXiv:2612.14414 (2026), Theorem 1 (last sentence) and Proposition 3

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib

namespace Liu2026

open Matrix

theorem sharp_proj (m : ℕ) :
    ∃ A : Fin m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ, (∀ j, (A j).IsHermitian) ∧
      ¬ ∃ P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ, IsRankProj 2 P ∧ ∀ j, PScalar P (A j) := by
  sorry

end Liu2026
