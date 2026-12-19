-- Prove2me | Theorems.hex_56.hex_58.Thm_Aird2026_cor_proj_unit_rank_odd
-- name    : Aird2026.cor_proj_unit_rank_odd
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T20:18:20.93163+00:00
-- url     : https://prove2.me/theorems/5658d9d4-4394-557d-8d8b-fe641b826230
-- title:
--   Corollary 5.1: r_n(m) = max over primes q | n of c_q(m) for odd n
-- statement:
--   For n, m >= 2 with n odd, r_n(m) equals the maximum over prime divisors q of n of c_q(m).
-- source:
--   T. Aird, Minimum generating sets of matrix groups and monoids over finite integer rings, arXiv:2612.24475 (2026), Corollary 5.1

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib

namespace Aird2026

open Matrix
open scoped MatrixGroups

theorem cor_proj_unit_rank_odd (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) (ho : Odd n) :
    projUnitRank n m = n.primeFactors.sup (fun q => cq q m) := by
  sorry

end Aird2026
