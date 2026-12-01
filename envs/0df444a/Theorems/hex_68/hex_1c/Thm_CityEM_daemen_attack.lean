-- Prove2me | Theorems.hex_68.hex_1c.Thm_CityEM_daemen_attack
-- name    : CityEM.daemen_attack
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:16:42.823017+00:00
-- url     : https://prove2.me/theorems/681cbb84-05e9-596b-8931-8c92be199757
-- title:
--   Daemen's attack: the Even–Mansour bound is tight
-- statement:
--   Let $X = (\mathbb Z/2)^n$ (so $N = 2^n$ and $+$ is XOR) and let $i,j$ satisfy $i+j\ge 2$ and $i+j+3\le n$. There is a single deterministic distinguisher making at most $2\cdot 2^j+1$ construction queries and at most $2\cdot 2^i+1$ public-permutation queries whose advantage is at least $$\frac{2^{i+j}}{2^{n+1}}$$ both against two-key Even–Mansour and against single-key Even–Mansour. Since $q_e q_p \approx 4\cdot 2^{i+j}$, this matches the upper bound $2q_eq_p/N$ up to a constant factor.
-- source:
--   Daemen, Limitations of the Even–Mansour construction, ASIACRYPT 1991, https://doi.org/10.1007/3-540-57332-1_17

import Definitions.hex_f6.hex_84.Def_CityEM

namespace CityEM

/-- The bound is tight up to a constant (Daemen's attack). On `n`-bit blocks, with
`2·2^j + 1` construction queries and `2·2^i + 1` permutation queries, some adversary has
advantage at least `2^(i+j) / 2^(n+1)` against both two-key and single-key Even–Mansour. -/
theorem daemen_attack (n i j : ℕ) (hij : 2 ≤ i + j) (hn : i + j + 3 ≤ n) :
    ∃ D : LubyRackoff.Dist (Query (Fin n → ZMod 2)) (Fin n → ZMod 2),
      QueryBounded D (2 * 2 ^ j + 1) (2 * 2 ^ i + 1) ∧
      (2 : ℝ) ^ (i + j) / 2 ^ (n + 1) ≤ emAdv D ∧
      (2 : ℝ) ^ (i + j) / 2 ^ (n + 1) ≤ emAdv1 D := by
  sorry

end CityEM
