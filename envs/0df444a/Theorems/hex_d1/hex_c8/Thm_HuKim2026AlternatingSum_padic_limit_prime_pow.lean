-- Prove2me | Theorems.hex_d1.hex_c8.Thm_HuKim2026AlternatingSum_padic_limit_prime_pow
-- name    : HuKim2026AlternatingSum.padic_limit_prime_pow
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:53:44.377295+00:00
-- url     : https://prove2.me/theorems/d1c8a8a9-d1a4-57a5-9651-e266bfd75839
-- title:
--   Section 4: for odd p, S_{p^N}(f) tends to Lambda(f) in Q_p
-- statement:
--   For an odd prime p and every polynomial f, S_{p^N}(f) tends to Lambda(f) in Q_p as N tends to infinity.
-- source:
--   S. Hu and M.-S. Kim, Two endpoints of an alternating sum, arXiv:2612.13144 (2026), Section 4

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Mathlib

namespace HuKim2026AlternatingSum

open Polynomial Finset Filter Topology

theorem padic_limit_prime_pow (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (f : ℚ[X]) :
    Tendsto (fun N : ℕ => ((S (p ^ N) f : ℚ) : ℚ_[p])) atTop (𝓝 ((Lam f : ℚ) : ℚ_[p])) := by
  sorry

end HuKim2026AlternatingSum
