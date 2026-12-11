-- Prove2me | Theorems.hex_cf.hex_9a.Thm_CardinCollinsNagatsu2026_singleton_sharp
-- name    : CardinCollinsNagatsu2026.singleton_sharp
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:29:01.281501+00:00
-- url     : https://prove2.me/theorems/cf9a3ae5-1fe1-5b5d-81ed-3af2f72b2489
-- title:
--   Sharp lower bound a_k/ã_k - 1 >= 2k^3/(27N)
-- statement:
--   For 2 <= k <= N, a_k(N)/ã_k(N) - 1 >= 2k^3/(27N).
-- source:
--   Y. Cardin, B. Collins and M. Nagatsu, Moments of centered monomials in random permutation matrices, arXiv:2612.13224v1 (2026), Section 4.1, Corollary (label cor:singleton-sharp)

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026

open Finset

theorem singleton_sharp (N k : ℕ) (hk2 : 2 ≤ k) (hkN : k ≤ N) :
    2 * (k : ℝ) ^ 3 / (27 * N) ≤ diagMoment N k / aTilde N k - 1 := by sorry

end CardinCollinsNagatsu2026
