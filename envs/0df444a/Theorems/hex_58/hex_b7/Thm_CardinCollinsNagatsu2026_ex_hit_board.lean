-- Prove2me | Theorems.hex_58.hex_b7.Thm_CardinCollinsNagatsu2026_ex_hit_board
-- name    : CardinCollinsNagatsu2026.ex_hit_board
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:27:20.034607+00:00
-- url     : https://prove2.me/theorems/58b74432-4573-516d-9291-0a4b02b91c69
-- title:
--   Worked example: the board (1,1),(1,2),(1,3),(2,1),(3,4)
-- statement:
--   For N >= 4, the expected product of the centered entries on this board equals 8/(N^5 (N-1)(N-2)).
-- source:
--   Y. Cardin, B. Collins and M. Nagatsu, Moments of centered monomials in random permutation matrices, arXiv:2612.13224v1 (2026), Section 6.3, board example after the hit formula

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026

open Finset

theorem ex_hit_board {N : ℕ} (hN : 4 ≤ N) :
    permExp N (fun g => ∏ e ∈ ({(0, 0), (0, 1), (0, 2), (1, 0), (2, 3)} :
      Finset (Fin 4 × Fin 4)).image (fun p => (Fin.castLE hN p.1, Fin.castLE hN p.2)),
        centered N (entry e) g) =
      8 / ((N : ℝ) ^ 5 * ((N : ℝ) - 1) * ((N : ℝ) - 2)) := by sorry

end CardinCollinsNagatsu2026
