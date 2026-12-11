-- Prove2me | Theorems.hex_d7.hex_88.Thm_CardinCollinsNagatsu2026_singleton_recurrence
-- name    : CardinCollinsNagatsu2026.singleton_recurrence
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:26:17.645017+00:00
-- url     : https://prove2.me/theorems/d788ff99-3c6f-52d1-bf36-85a03fef9f85
-- title:
--   The recurrence for a_k(N)
-- statement:
--   For 2 <= k <= N, a_k = 2(k-1)/(N(N-k+1)) a_{k-1} + (k-1)/(N^2(N-k+1)) a_{k-2}.
-- source:
--   Y. Cardin, B. Collins and M. Nagatsu, Moments of centered monomials in random permutation matrices, arXiv:2612.13224v1 (2026), Section 4.1, recurrence (label eq:ak-recurrence), from Collins and Nagatsu eq. (16)

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026

open Finset

theorem singleton_recurrence (N k : ℕ) (hk2 : 2 ≤ k) (hkN : k ≤ N) :
    diagMoment N k = 2 * ((k : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - k + 1)) * diagMoment N (k - 1) +
      ((k : ℝ) - 1) / ((N : ℝ) ^ 2 * ((N : ℝ) - k + 1)) * diagMoment N (k - 2) := by sorry

end CardinCollinsNagatsu2026
