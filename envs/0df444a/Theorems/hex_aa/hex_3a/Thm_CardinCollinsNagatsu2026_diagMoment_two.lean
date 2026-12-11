-- Prove2me | Theorems.hex_aa.hex_3a.Thm_CardinCollinsNagatsu2026_diagMoment_two
-- name    : CardinCollinsNagatsu2026.diagMoment_two
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:26:41.035878+00:00
-- url     : https://prove2.me/theorems/aa3a217c-6583-5ce0-8bd6-25568ede28e1
-- title:
--   a_2(N) = 1/(N^2(N-1))
-- statement:
--   For N >= 2, a_2(N) = 1/(N^2 (N-1)).
-- source:
--   Y. Cardin, B. Collins and M. Nagatsu, Moments of centered monomials in random permutation matrices, arXiv:2612.13224v1 (2026), Section 4.1 (Singleton blocks and the transition)

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026

open Finset

theorem diagMoment_two (N : ℕ) (hN : 2 ≤ N) :
    diagMoment N 2 = 1 / ((N : ℝ) ^ 2 * ((N : ℝ) - 1)) := by sorry

end CardinCollinsNagatsu2026
