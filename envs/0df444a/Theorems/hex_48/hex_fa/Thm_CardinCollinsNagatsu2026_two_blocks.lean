-- Prove2me | Theorems.hex_48.hex_fa.Thm_CardinCollinsNagatsu2026_two_blocks
-- name    : CardinCollinsNagatsu2026.two_blocks
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:23:55.805232+00:00
-- url     : https://prove2.me/theorems/48fa553e-ccc6-5388-a4bb-d761227e0ccb
-- title:
--   Two blocks: E([Z_1][Z_2]) = p_N(E_1 u E_2) - p_N(E_1) p_N(E_2)
-- statement:
--   The T = 2 case of Proposition 2.1.
-- source:
--   Y. Cardin, B. Collins and M. Nagatsu, Moments of centered monomials in random permutation matrices, arXiv:2612.13224v1 (2026), Section 2.1, Proposition prop:direct with T = 2

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026

open Finset

theorem two_blocks {N : ℕ} (E1 E2 : Finset (Fin N × Fin N)) :
    permExp N (fun g => centered N (monomial E1) g * centered N (monomial E2) g) =
      matchProb N (E1 ∪ E2) - matchProb N E1 * matchProb N E2 := by sorry

end CardinCollinsNagatsu2026
