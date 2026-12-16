-- Prove2me | Theorems.hex_72.hex_7d.Thm_Liu2026_four_directions
-- name    : Liu2026.four_directions
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:28:58.184486+00:00
-- url     : https://prove2.me/theorems/727d4e8b-2a20-546b-9094-a23956a0b965
-- title:
--   Section 4: the four-direction identity sum_u tr(K (wu)^H D (wu)) = 0
-- statement:
--   For traceless K, any k x k D and any k x 2 w, the sum over u in {I, i sigma1, i sigma2, i sigma3} of tr(K (w u)^H D (w u)) is zero.
-- source:
--   B. Liu, Rank-two scalar compressions and the dimension threshold for a correctable qubit, arXiv:2612.14414 (2026), Section 4, 'Four directions force descent'

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib

namespace Liu2026

open Matrix

theorem four_directions (k : ℕ) (K : Matrix (Fin 2) (Fin 2) ℂ) (ht : K.trace = 0)
    (D : Matrix (Fin k) (Fin k) ℂ) (w : Matrix (Fin k) (Fin 2) ℂ) :
    ∑ u, (K * (w * U4 u)ᴴ * D * (w * U4 u)).trace = 0 := by
  sorry

end Liu2026
