-- Prove2me | Theorems.hex_a0.hex_31.Thm_CardinCollinsNagatsu2026_singleton_binomial
-- name    : CardinCollinsNagatsu2026.singleton_binomial
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:25:55.073132+00:00
-- url     : https://prove2.me/theorems/a031d26b-0512-59e8-8e59-f24b185dba24
-- title:
--   Binomial formula for a_k(N)
-- statement:
--   For k <= N, a_k(N) = sum_{j=0}^k C(k,j) (-1/N)^{k-j}/(N)_j.
-- source:
--   Y. Cardin, B. Collins and M. Nagatsu, Moments of centered monomials in random permutation matrices, arXiv:2612.13224v1 (2026), Section 4.1, singleton binomial formula (label eq:singleton-binomial)

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026

open Finset

theorem singleton_binomial (N k : ℕ) (hk : k ≤ N) :
    diagMoment N k = ∑ j ∈ range (k + 1), (k.choose j : ℝ) * (-1 / (N : ℝ)) ^ (k - j) /
      (N.descFactorial j : ℝ) := by sorry

end CardinCollinsNagatsu2026
